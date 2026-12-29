import MarkovEquilibrium.Revision.Contract
import MarkovEquilibrium.Revision.BoundaryPolicy
import MarkovEquilibrium.Revision.Every

/-! Theorem 1(d) and Theorem 6(i), (iii). -/
noncomputable section
namespace MarkovEquilibrium.Revision
open Model PrimitiveBounds TreeIsomorphism Paper PaperCE MarkovPolicy Statements Continuation
variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
namespace Impatient

/-- Only the static primitives agree. The transition matrices, discounts
and individual divisions of pledgeable endowment may differ. -/
structure SameStatic (M N : Economy H S) : Prop where
  gamma : N.gamma = M.gamma
  taste : N.taste = M.taste
  floor : N.floor = M.floor
  slack : N.slack = M.slack

theorem transfer_bounds {M N : Economy H S} (h : SameStatic M N)
    {K : ℝ} (b : Bounds M K) : Bounds N K := by
  have hr : N.resources = M.resources := by
    funext s
    have hs : (∑ i, N.pledgeable i s) = ∑ i, M.pledgeable i s := congrFun h.slack s
    simp only [Economy.resources,Economy.endowment,Finset.sum_add_distrib,h.floor,hs]
  have he : resourceCap N = resourceCap M := by rw [resourceCap,resourceCap,hr]
  have hl : lower N = lower M := by
    funext i s
    simp only [lower,surplusCap,rawCap,h.floor,h.taste,h.gamma,he]
  have hf : flow N = flow M := by
    funext i s x
    simp only [flow,rawFlow,h.floor,h.taste,h.gamma]
  refine ⟨b.one,b.card,he.trans_le b.cap,?_,?_,?_⟩
  · rw [hl]; exact b.floor
  · rw [h.taste,h.gamma,he]; exact b.utility
  · rw [hl,he,hf]; exact b.lip

def Small (M : Economy H S) : Prop :=
  ∃ K, Bounds M K ∧ M.beta ≤ 1/2 ∧ M.beta * rate K ^ 2 ≤ 1

theorem threshold (M : Economy H S) :
    ∃ t : ℝ, 0 < t ∧ ∀ N : Economy H S, SameStatic M N → N.beta ≤ t → Small N := by
  obtain ⟨K,b⟩ := bounds_exist M
  have hr := zero_lt_one.trans_le (rate_one b)
  refine ⟨min (1/2) (1/rate K ^ 2),by positivity,fun N h hn =>
    ⟨K,transfer_bounds h b,hn.trans (min_le_left _ _),?_⟩⟩
  exact (le_div_iff₀ (pow_pos hr 2)).mp (hn.trans (min_le_right _ _))

theorem inner_unique {M : Economy H S} {T : EventTree M J} {μ : H → ℝ}
    {z y : AllocationPrices H J} (h : Small M)
    (hz : InnerConfiguration M T μ z) (hy : InnerConfiguration M T μ y) : z = y := by
  obtain ⟨K,b,hb,hs⟩ := h
  exact unique b hb hs hz hy

variable [TopologicalSpace S] [DiscreteTopology S]

def UniformPolicy (M : Economy H S) : Prop :=
  ∃ P : StateSpace H S → ObservationSpace H, Continuous P ∧
    (∀ x, ValidObservation (P x)) ∧
    ∀ N : Economy H S, SameAggregate M N → ∀ {K : Type*} [Countable K],
      ∀ (T : EventTree N K) z, Equilibrium N T z → Represents N T P z

theorem small_policy [Nonempty H] (M : Economy H S) (hg : Small M) :
    UniformPolicy M := by
  let R := CanonicalTree.tree M
  let hex := fun s => inner_exists M (R s)
  have hu : ∀ s, ∀ {μ : H → ℝ} {z z' : AllocationPrices H ℕ},
      InnerConfiguration M (R s) μ z → InnerConfiguration M (R s) μ z' → z = z' :=
    fun _ => inner_unique hg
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

/-- The threshold is fixed before the transition matrix and discount,
the policy before any division of pledgeable endowment. -/
theorem theorem1d [Nonempty H] (M : Economy H S) :
    ∃ t : ℝ, 0 < t ∧ ∀ N : Economy H S, SameStatic M N → N.beta ≤ t → UniformPolicy N := by
  obtain ⟨t,ht,h⟩ := threshold M
  exact ⟨t,ht,fun N hs hb => small_policy N (h N hs hb)⟩

end Impatient
variable [TopologicalSpace S] [DiscreteTopology S]

theorem theorem6_i (M : Economy Bool S) (T : EventTree M J) (h : Boundary.Condition10 M) :
    EveryFinite M T :=
  theorem6_of_unique M T (fun _ => Boundary.inner_unique h)

theorem theorem6_iii (M : Economy Bool S) :
    ∃ t : ℝ, 0 < t ∧ ∀ N : Economy Bool S, Impatient.SameStatic M N → N.beta ≤ t →
      ∀ T : EventTree N J, EveryFinite N T := by
  obtain ⟨t,ht,h⟩ := Impatient.threshold M
  exact ⟨t,ht,fun N hs hb T => theorem6_of_unique N T
    (fun _ => Impatient.inner_unique (h N hs hb))⟩
end MarkovEquilibrium.Revision
