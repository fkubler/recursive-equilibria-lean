import MarkovEquilibrium.CanonicalTree

/-! Theorem 1(c), with policy uniformity across all divisions of the
pledgeable resources explicit in the order of the quantifiers. -/
noncomputable section
namespace MarkovEquilibrium.Paper
open Model Continuation MarkovPolicy Statements PaperCE TreeIsomorphism
variable {H S J : Type*} [Fintype H] [Fintype S] {M N : Economy H S}

/-- All primitives other than individual shares agree. -/
structure SameAggregate (M N : Economy H S) : Prop where
  beta : N.beta = M.beta
  gamma : N.gamma = M.gamma
  taste : N.taste = M.taste
  floor : N.floor = M.floor
  transition : N.transition = M.transition
  slack : N.slack = M.slack

namespace SameAggregate
variable (h : SameAggregate M N) (U : EventTree M J)

include h in
theorem resources : N.resources = M.resources := by
  funext s
  have hs : (∑ i, N.pledgeable i s) = ∑ i, M.pledgeable i s := congrFun h.slack s
  simp only [Economy.resources,Economy.endowment,Finset.sum_add_distrib,h.floor,hs]

def tree (h : SameAggregate M N) (U : EventTree M J) : EventTree N J where
  toRootedTree := U.toRootedTree
  shock := U.shock
  probability := U.probability
  probability_pos := U.probability_pos
  probability_root := U.probability_root
  children := U.children
  child_iff := U.child_iff
  child_probability := by rw [h.transition]; exact U.child_probability
  successor := by rw [h.transition]; exact U.successor

lemma q (z : AllocationPrices H J) (n : J) :
    nodeQ N (h.tree U) z n = nodeQ M U z n := by
  funext i
  simp only [nodeQ,utilityWeight,discountProbability,tree,h.beta,h.gamma,h.taste]

lemma obs (z : AllocationPrices H J) (n : J) :
    observation N (h.tree U) z n = observation M U z n := by
  simp only [observation,nodeWeights,h.q]

lemma inner {z : AllocationPrices H J} {μ : H → ℝ}
    (hz : InnerConfiguration N (h.tree U) μ z) : InnerConfiguration M U μ z := by
  have hw : ∀ i n, infiniteWealth N (h.tree U) i z.price (z.consumption i) n =
      infiniteWealth M U i z.price (z.consumption i) n := by
    intro i n
    simp only [infiniteWealth,h.floor,tree]
  have hi : ∀ i n, incomingQ N (h.tree U) μ z i n = incomingQ M U μ z i n := by
    intro i n
    simp only [incomingQ,h.q]
    rfl
  refine ⟨hz.mu_pos,hz.price_pos,hz.consumption_pos,?_,?_,?_,?_,?_⟩
  · intro n
    rw [hz.clearing,h.resources]
    rfl
  · rw [← h.resources]
    exact hz.finite_present_value
  · intro i n
    rw [← hw]
    exact hz.wealth_nonneg i n
  · intro i n
    rw [← hi,← h.q]
    exact hz.multiplier_drop i n
  · intro i n
    rw [← hi,← h.q,← hw]
    exact hz.complementarity i n
end SameAggregate

variable (M) [Nonempty H] [TopologicalSpace S] [DiscreteTopology S]

/-- A single stationary policy works for all divisions of aggregate
pledgeable resources, all initial shocks, and all competitive equilibria.
The index type of the event tree can also be chosen after the policy. -/
theorem theorem1c_uniform (hg : ∀ i, M.gamma i ≤ 2) :
    ∃ P : StateSpace H S → ObservationSpace H, Continuous P ∧
      (∀ x, ValidObservation (P x)) ∧
      ∀ N : Economy H S, SameAggregate M N → ∀ {K : Type*} [Countable K],
        ∀ (T : EventTree N K) z, Equilibrium N T z → Represents N T P z := by
  let R := CanonicalTree.tree M
  let hex := fun s => inner_exists M (R s)
  have hu : ∀ s, ∀ {μ : H → ℝ} {z z' : AllocationPrices H ℕ},
      InnerConfiguration M (R s) μ z → InnerConfiguration M (R s) μ z' → z = z' :=
    fun s => PaperPolicy.unique M (R s) hg
  refine ⟨policy M R hex, continuous_policy_of_unique M R hex hu,policy_valid M R hex,?_⟩
  intro N h K _ T z he n
  have hz := (equilibrium_iff N T).mp he
  let w : IncomingWeights (H := H) :=
    ⟨nodeWeights N T z (T.parent n), Regularity.ce_nodeWeights_valid_from_primitives N T hz (T.parent n)⟩
  let U := R (T.shock n)
  have hr : (h.tree U).shock (h.tree U).root = T.shock n := CanonicalTree.root_shock M _
  have hl := ce_normalizedRestrictionTo_inner N T (h.tree U) hz n hr
  have hs := selectedInner_spec M U (hex (T.shock n)) (weightsToMultiplier w)
  have e := hu (T.shock n) (h.inner U hl) hs
  have ho := ce_normalizedRestrictionTo_observation N T (h.tree U) hz n hr
  rw [h.obs,e] at ho
  exact ⟨w.property,ho.symm⟩

end MarkovEquilibrium.Paper
