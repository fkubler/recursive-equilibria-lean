import MarkovEquilibrium.CanonicalTree
import MarkovEquilibrium.Revision.Intervals

/-!
## Appendix C.3. Every equilibrium under uniqueness

Use the first normalized weight as a bounded increasing coordinate for
the ratio. If this weight rises, the new weight is the smallest one
realized at this shock. Change the root multiplier in a restricted
continuation and use uniqueness on a common reference tree.
-/

noncomputable section
namespace MarkovEquilibrium.Revision
open Model Restriction Regularity TreeIsomorphism Continuation TwoAcyclic Statements
variable {S J : Type*} [Fintype S] [Countable J]
variable (M : Economy Bool S) (T : EventTree M J) {z : AllocationPrices Bool J}

def UniqueAtShocks : Prop :=
  ∀ s : S, ∀ {μ : Bool → ℝ} {y y' : AllocationPrices Bool ℕ},
    InnerConfiguration M (CanonicalTree.tree M s) μ y →
    InnerConfiguration M (CanonicalTree.tree M s) μ y' → y = y'

private lemma reroot {μ ν : Bool → ℝ} (hz : InnerConfiguration M T μ z)
    (hν : ∀ i, nodeQ M T z T.root i ≤ ν i)
    (h0 : ∀ i, nodeQ M T z T.root i < ν i →
      infiniteWealth M T i z.price (z.consumption i) T.root = 0) :
    InnerConfiguration M T ν z := by
  have hp (i : Bool) : 0 < nodeQ M T z T.root i :=
    div_pos (mul_pos (utilityWeight_pos _ _ _ _)
      (Real.rpow_pos_of_pos (hz.consumption_pos _ _) _)) (hz.price_pos _)
  refine ⟨fun i => (hp i).trans_le (hν i), hz.price_pos, hz.consumption_pos,
    hz.clearing, hz.finite_present_value, hz.wealth_nonneg, ?_, ?_⟩
  · intro i j
    by_cases e : j = T.root
    · simpa [e,incomingQ] using hν i
    · simpa [incomingQ,e] using hz.multiplier_drop i j
  · intro i j
    by_cases e : j = T.root
    · subst j
      rcases (hν i).eq_or_lt with h | h
      · simp [incomingQ,h]
      · simp [incomingQ,h0 i h]
    · simpa [incomingQ,e] using hz.complementarity i j

def oddsQ (z : AllocationPrices Bool J) (i : Bool) (n : J) : ℝ :=
  nodeQ M T z n i / nodeQ M T z n (!i)

private lemma weight_formula (hz : CompetitiveEquilibrium M T z) (i : Bool) (n : J) :
    nodeWeights M T z n i = 1 / (1 + oddsQ M T z i n) := by
  have h := ce_nodeQ_pos_from_primitives M T hz false n
  have k := ce_nodeQ_pos_from_primitives M T hz true n
  cases i <;> simp only [nodeWeights, normalizedInverse, Fintype.sum_bool,
    oddsQ, Bool.not_false, Bool.not_true] <;> field_simp <;> ring_nf <;> simp

private lemma odds_decrease (hz : CompetitiveEquilibrium M T z) (i : Bool) (n m : J)
    (he : nodeWeights M T z n i < nodeWeights M T z m i) :
    oddsQ M T z i m < oddsQ M T z i n := by
  rw [weight_formula M T hz, weight_formula M T hz] at he
  have h : 0 < oddsQ M T z i n := div_pos
    (ce_nodeQ_pos_from_primitives M T hz _ _) (ce_nodeQ_pos_from_primitives M T hz _ _)
  exact lt_of_not_ge fun hle => not_le.mpr he
    (one_div_le_one_div_of_le (by linarith : 0 < 1 + oddsQ M T z i n)
      (by linarith))

theorem zero_on_rise (hz : CompetitiveEquilibrium M T z) (i : Bool) (n : J)
    (hr : nodeWeights M T z (T.parent n) i < nodeWeights M T z n i) :
    infiniteWealth M T i z.price (z.consumption i) n = 0 := by
  have hn : n ≠ T.root := by
    intro e
    simp [e,T.parent_root] at hr
  have hh := odds_decrease M T hz i _ _ hr
  have he : nodeQ M T z (T.parent n) i ≠ nodeQ M T z n i := by
    intro e
    unfold oddsQ at hh
    rw [e] at hh
    exact not_le.mpr hh (div_le_div_of_nonneg_left (ce_nodeQ_pos_from_primitives M T hz i n).le
      (ce_nodeQ_pos_from_primitives M T hz (!i) n)
      (ce_nodeQ_antitone_from_primitives M T hz (!i) hn))
  exact (mul_eq_zero.mp (ce_nodeQ_complementary_from_primitives M T hz i hn)).resolve_left
    (sub_ne_zero.mpr he)

/-- Fix the other household's incoming and outgoing multipliers at one.
A household with zero wealth can be assigned any higher incoming multiplier. -/
private lemma transfer (hz : CompetitiveEquilibrium M T z) (i : Bool) (n : J)
    (s : S) (hs : T.shock n = s) (a : ℝ) (ha : oddsQ M T z i n ≤ a)
    (h0 : oddsQ M T z i n < a → infiniteWealth M T i z.price (z.consumption i) n = 0) :
    ∃ y, InnerConfiguration M (CanonicalTree.tree M s) (fun h => if h = i then a else 1) y ∧
      nodeQ M (CanonicalTree.tree M s) y (CanonicalTree.tree M s).root i = oddsQ M T z i n := by
  let U := descendantTree M T n
  let R := CanonicalTree.tree M s
  let κ := (nodeQ M T z n (!i))⁻¹
  have hk : 0 < κ := inv_pos.mpr (ce_nodeQ_pos_from_primitives M T hz _ _)
  let y := restrictedAllocation M T n κ z
  have hi : nodeQ M U y U.root i = oddsQ M T z i n := by
    rw [restricted_nodeQ M T hz.1 n hk]
    exact (div_eq_inv_mul _ _).symm
  have ho : nodeQ M U y U.root (!i) = 1 := by
    rw [restricted_nodeQ M T hz.1 n hk]
    exact inv_mul_cancel₀ (ce_nodeQ_pos_from_primitives M T hz (!i) n).ne'
  have hx : InnerConfiguration M U (fun h => if h = i then a else 1) y := by
    refine reroot M U (ce_subtree_innerConfiguration M T hz n hk) ?_ ?_
    · intro j
      by_cases e : j = i
      · simpa only [e,if_true,hi] using ha
      · have en : j = !i := by cases i <;> cases j <;> simp at e ⊢
        rw [if_neg e,en,ho]
    · intro j hj
      by_cases e : j = i
      · subst j
        rw [if_pos rfl,hi] at hj
        rw [restricted_wealth M T n κ z]
        exact div_eq_zero_iff.mpr (Or.inl (h0 hj))
      · have en : j = !i := by cases i <;> cases j <;> simp at e ⊢
        rw [if_neg e,en,ho] at hj
        exact (lt_irrefl _ hj).elim
  let E := eventTreeIso M R U ((CanonicalTree.root_shock M s).trans hs.symm)
  refine ⟨_,pullback_innerConfiguration M R U E hx,?_⟩
  rw [pullback_nodeQ M R U E,E.root]
  exact hi

theorem rise_minimum (hu : UniqueAtShocks M) (hz : CompetitiveEquilibrium M T z)
    (i : Bool) {n m : J} (hs : T.shock n = T.shock m)
    (hr : nodeWeights M T z (T.parent n) i < nodeWeights M T z n i) :
    nodeWeights M T z n i ≤ nodeWeights M T z m i := by
  by_contra! he
  have hd := odds_decrease M T hz i m n he
  obtain ⟨x,hx,ex⟩ := transfer M T hz i n _ hs _ hd.le (fun _ => zero_on_rise M T hz i n hr)
  obtain ⟨y,hy,ey⟩ := transfer M T hz i m _ rfl _ le_rfl (fun h => (lt_irrefl _ h).elim)
  have eq := hu _ hx hy
  rw [eq,ey] at ex
  exact hd.ne ex.symm

private lemma minimum_endpoint (hu : UniqueAtShocks M) (hz : CompetitiveEquilibrium M T z)
    (i : Bool) (s : S) :
    ∃ a : ℝ, (∀ n, T.shock n = s → a ≤ nodeWeights M T z n i) ∧
      (∀ n, T.shock n = s → nodeWeights M T z (T.parent n) i < nodeWeights M T z n i →
        nodeWeights M T z n i = a) ∧ ((¬ ∃ n, T.shock n = s) → a = 0) := by
  by_cases he : ∃ n, T.shock n = s ∧ nodeWeights M T z (T.parent n) i < nodeWeights M T z n i
  · obtain ⟨n,hs,hr⟩ := he
    refine ⟨nodeWeights M T z n i, fun m hm => rise_minimum M T hu hz i (hs.trans hm.symm) hr,
      fun m hm hm' => le_antisymm (rise_minimum M T hu hz i (hm.trans hs.symm) hm')
        (rise_minimum M T hu hz i (hs.trans hm.symm) hr), fun h => (h ⟨n,hs⟩).elim⟩
  · exact ⟨0, fun n _ => ((ce_nodeWeights_valid_from_primitives M T hz n).1 i).le,
      fun n hs hr => (he ⟨n,hs,hr⟩).elim, fun _ => rfl⟩

theorem realized_intervals (hu : UniqueAtShocks M) (hz : CompetitiveEquilibrium M T z) :
    ∃ a b : S → ℝ, (∀ s, a s ≤ b s) ∧ ∀ n, nodeWeights M T z n false =
      clamp (a (T.shock n)) (b (T.shock n)) (nodeWeights M T z (T.parent n) false) := by
  choose a ha ra ea using minimum_endpoint M T hu hz false
  choose d hd rd ed using minimum_endpoint M T hu hz true
  have sum (n : J) : nodeWeights M T z n true + nodeWeights M T z n false = 1 := by
    simpa only [Fintype.sum_bool] using (ce_nodeWeights_valid_from_primitives M T hz n).2
  refine ⟨a,fun s => 1 - d s, ?_, ?_⟩
  · intro s
    change a s ≤ 1 - d s
    by_cases he : ∃ n, T.shock n = s
    · obtain ⟨n,hn⟩ := he
      linarith only [ha s n hn,hd s n hn,sum n]
    · rw [ea s he,ed s he]
      norm_num
  · intro n
    have lo := ha (T.shock n) n rfl
    have hi : nodeWeights M T z n false ≤ 1 - d (T.shock n) := by
      linarith only [sum n, hd (T.shock n) n rfl]
    rcases lt_trichotomy (nodeWeights M T z (T.parent n) false) (nodeWeights M T z n false)
      with up | eq | dn
    · have h := ra (T.shock n) n rfl up
      rw [clamp, max_eq_left ((min_le_right _ _).trans (up.le.trans h.le))]
      exact h
    · rw [eq,clamp_fixed ⟨lo,hi⟩]
    · have e := rd (T.shock n) n rfl (by linarith only [dn,sum n,sum (T.parent n)])
      have h : nodeWeights M T z n false = 1 - d (T.shock n) := by linarith only [sum n,e]
      rw [clamp, min_eq_left (h.ge.trans dn.le), max_eq_right (lo.trans hi)]
      exact h

theorem support_of_unique (hu : UniqueAtShocks M) (hz : PaperCE.Equilibrium M T z) :
    SupportBound M T z (2 * Fintype.card S - 1) := by
  have he := (PaperCE.equilibrium_iff M T).mp hz
  obtain ⟨a,b,hab,hstep⟩ := realized_intervals M T hu he
  refine bound_of_scalar M T z (fun n => nodeWeights M T z n false)
    (fun x i => if i then 1-x else x) ?_ (clamp_count M T a b _ hab hstep)
  intro n
  funext i
  cases i
  · rfl
  · have h := (ce_nodeWeights_valid_from_primitives M T he n).2
    rw [Fintype.sum_bool] at h
    change nodeWeights M T z n true = 1 - nodeWeights M T z n false
    linarith only [h]

variable [TopologicalSpace S] [DiscreteTopology S]

def EveryFinite : Prop :=
  ∃ P : StateSpace Bool S → ObservationSpace Bool, Continuous P ∧
    (∀ x, ValidObservation (P x)) ∧ ∀ z, PaperCE.Equilibrium M T z →
      Represents M T P z ∧ SupportBound M T z (2 * Fintype.card S - 1)

/-- Appendix C.3, Step 1. Continuation uniqueness implies a continuous
common policy and the sharp upper bound on every realized support. -/
theorem theorem6_of_unique (hu : UniqueAtShocks M) : EveryFinite M T := by
  let R := CanonicalTree.tree M
  have hex := fun s => Paper.inner_exists M (R s)
  exact ⟨MarkovPolicy.policy M R hex,
    MarkovPolicy.continuous_policy_of_unique M R hex hu, MarkovPolicy.policy_valid M R hex,
    fun z hz => ⟨MarkovPolicy.policy_represents_ce_of_unique M T R (CanonicalTree.root_shock M)
      hex hu ((PaperCE.equilibrium_iff M T).mp hz), support_of_unique M T hu hz⟩⟩

theorem theorem6_low_risk (hg : ∀ h, M.gamma h ≤ 2) : EveryFinite M T :=
  theorem6_of_unique M T (fun s => PaperPolicy.unique M (CanonicalTree.tree M s) hg)

end MarkovEquilibrium.Revision
