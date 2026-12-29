import MarkovEquilibrium.DemandBounds

/-!
# The finite fixed point

The topological fixed-point principle is isolated explicitly. It is only
applied to a product of an ordinary price box and the standard simplex.
Prices use coordinate projection. Simplex coordinates increase in response
to negative budget residuals and are then renormalized.
-/

noncomputable section
open scoped BigOperators

namespace MarkovEquilibrium.FinitePrimitives
open Model
variable {H N : Type*} [Fintype H] [Fintype N]

/-- Finite-dimensional Brouwer principle, stated as an explicit input.
All instantiations below have E = (N → ℝ) × (H → ℝ). -/
def Brouwer (E : Type*) [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] : Prop :=
  ∀ K : Set E, K.Nonempty → IsCompact K → Convex ℝ K →
    ∀ f : K → K, Continuous f → ∃ x, f x = x

abbrev PriceBrouwer (N H : Type*) := Brouwer ((N → ℝ) × (H → ℝ))

private def boxAndSimplex (H : Type*) [Fintype H] (lo hi : N → ℝ) :=
  Set.Icc lo hi ×ˢ stdSimplex ℝ H

private theorem box_signs_of_clipping {lo hi p r : ℝ}
    (h : max lo (min hi (p - r)) = p) :
    (lo < p → r ≤ 0) ∧ (p < hi → 0 ≤ r) := by
  constructor
  · intro hl
    by_contra! hn
    exact (not_lt_of_ge h.ge) (max_lt hl ((min_le_right _ _).trans_lt (sub_lt_self p hn)))
  · intro hu
    by_contra! hn
    have ht : p < min hi (p - r) := lt_min hu (by linarith)
    exact (ht.trans_le ((le_max_right _ _).trans h.le)).false

private theorem budget_zero_of_renormalization (v : stdSimplex ℝ H) (B : H → ℝ)
    (hfixed : ∀ h, (v.val h + max 0 (-B h)) / (1 + ∑ k, max 0 (-B k)) = v.val h)
    (hsum : ∑ h, B h = 0) (hface : ∀ h, v.val h = 0 → B h ≤ 0) :
    ∀ h, B h = 0 := by
  let t := ∑ h, max 0 (-B h)
  have ht : 0 ≤ t := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hbudget : ∀ h, B h ≤ 0 := by
    intro h
    rcases (v.property.1 h).eq_or_lt with he | hv
    · exact hface h he.symm
    by_contra! hp
    have he : v.val h + max 0 (-B h) = v.val h * (1 + t) :=
      (div_eq_iff (by linarith : 1 + t ≠ 0)).mp (hfixed h)
    rw [max_eq_left (neg_nonpos.mpr hp.le)] at he
    have ht0 : t = 0 := (mul_eq_zero.mp (show v.val h * t = 0 by linarith)).resolve_left hv.ne'
    have hnonneg (k : H) : 0 ≤ B k := by
      have hu : max 0 (-B k) ≤ t := Finset.single_le_sum
        (f := fun j => max 0 (-B j)) (fun i _ => le_max_left _ _) (Finset.mem_univ k)
      linarith [le_max_right (0:ℝ) (-B k)]
    exact hp.ne ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnonneg k)).mp hsum h
      (Finset.mem_univ h)).symm
  exact fun h => (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hbudget i)).mp hsum h
    (Finset.mem_univ h)

omit [Fintype N] in
private theorem joint_fixed_point [Nonempty H] (hfp : PriceBrouwer N H) (lo hi : N → ℝ)
    (hlh : ∀ n, lo n < hi n)
    (F : boxAndSimplex H lo hi → N → ℝ) (B : boxAndSimplex H lo hi → H → ℝ)
    (hF : Continuous F) (hB : Continuous B) :
    ∃ x : boxAndSimplex H lo hi,
      BoxSigns lo hi x.val.1 (F x) ∧
      ((∑ h, B x h) = 0 → (∀ h, x.val.2 h = 0 → B x h ≤ 0) → ∀ h, B x h = 0) := by
  classical
  let K := boxAndSimplex H lo hi
  let t := fun x : K => ∑ h, max (0 : ℝ) (-B x h)
  have htp (x : K) : 0 < 1 + t x := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => le_max_left _ _)
  let P := fun (x : K) n => max (lo n) (min (hi n) (x.val.1 n - F x n))
  let V := fun (x : K) h => (x.val.2 h + max 0 (-B x h)) / (1 + t x)
  have hmem (x : K) : (P x, V x) ∈ K := by
    refine ⟨⟨fun n => le_max_left _ _, fun n =>
      max_le (hlh n).le (min_le_left _ _)⟩, ?_, ?_⟩
    · intro h
      exact div_nonneg (add_nonneg (x.property.2.1 h) (le_max_left _ _)) (htp x).le
    · simp only [V, ← Finset.sum_div, Finset.sum_add_distrib, x.property.2.2]
      exact div_self (htp x).ne'
  let f : K → K := fun x => ⟨(P x, V x), hmem x⟩
  have htc : Continuous t := continuous_finset_sum _ fun h _ =>
    continuous_const.max (((continuous_apply h).comp hB).neg)
  have hfc : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply continuous_pi
      intro n
      exact continuous_const.max (continuous_const.min
        (((continuous_apply n).comp (continuous_fst.comp continuous_subtype_val)).sub
          ((continuous_apply n).comp hF)))
    · apply continuous_pi
      intro h
      exact ((((continuous_apply h).comp (continuous_snd.comp continuous_subtype_val)).add
        (continuous_const.max ((continuous_apply h).comp hB).neg)).div
        (continuous_const.add htc) (fun x => (htp x).ne'))
  have hne : K.Nonempty :=
    ⟨(lo, Pi.single (Classical.arbitrary H) 1), ⟨le_rfl, fun n => (hlh n).le⟩,
      single_mem_stdSimplex ℝ _⟩
  have hco : IsCompact K := isCompact_Icc.prod (isCompact_stdSimplex H)
  have hcv : Convex ℝ K := (convex_Icc lo hi).prod (convex_stdSimplex ℝ H)
  obtain ⟨x, hx⟩ := hfp K hne hco hcv f hfc
  have he : (P x, V x) = x.val := congrArg Subtype.val hx
  exact ⟨x, fun n => box_signs_of_clipping (congrFun (congrArg Prod.fst he) n),
    budget_zero_of_renormalization ⟨x.val.2, x.property.2⟩ (B x)
      (fun h => congrFun (congrArg Prod.snd he) h)⟩

def budgetResidual (ω c : H → N → ℝ) (p : N → ℝ) (h : H) :=
  ∑ n, p n * (c h n - ω h n)

/-- The product fixed point clears the auxiliary markets. If the ordinary
budgets are nonpositive on active lower faces, they are all zero. -/
theorem finite_price_and_weight (M : FiniteEconomy H N) (hfp : PriceBrouwer N H)
    (μ : stdSimplex ℝ H → PriceDomain H) (hμ : Continuous μ)
    (L U : ℝ) (hL : 0 < L) (hU : 0 < U)
    (hμL : ∀ w h, L ≤ (μ w).val h) (hμU : ∀ w h, (μ w).val h ≤ U)
    (ω : H → N → ℝ) :
    ∃ (w : stdSimplex ℝ H) (p : PriceDomain N),
      IsFiniteClearing (withMu M (μ w)) p.val (demand (withMu M (μ w)) p) ∧
      ((∀ n, ∑ h, ω h n = M.resources n) →
        (∀ h, w.val h = 0 → budgetResidual ω (demand (withMu M (μ w)) p) p.val h ≤ 0) →
        ∀ h, budgetResidual ω (demand (withMu M (μ w)) p) p.val h = 0) := by
  letI := M.households_nonempty
  obtain ⟨lo, hi, hlo, hlh, hbox⟩ := uniform_clearing_box M L U hL hU
  let K := boxAndSimplex H lo hi
  let w : K → stdSimplex ℝ H := fun x => ⟨x.val.2, x.property.2⟩
  let p : K → PriceDomain N := fun x => ⟨x.val.1, fun n => (hlo n).trans_le (x.property.1.1 n)⟩
  let c := fun x : K => demand (withMu M (μ (w x))) (p x)
  let F := fun (x : K) n => M.resources n - ∑ h, c x h n
  let B := fun x : K => budgetResidual ω (c x) (p x).val
  have hw : Continuous w := Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _
  have hp : Continuous p := Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  have hc : Continuous c := (demand_joint_continuous M).comp ((hμ.comp hw).prodMk hp)
  have hF : Continuous F := by
    apply continuous_pi
    intro n
    exact continuous_const.sub (continuous_finset_sum _ fun h _ =>
      (continuous_apply n).comp ((continuous_apply h).comp hc))
  have hB : Continuous B := by
    apply continuous_pi
    intro h
    exact continuous_finset_sum _ fun n _ =>
      ((continuous_apply n).comp (continuous_subtype_val.comp hp)).mul
        (((continuous_apply n).comp ((continuous_apply h).comp hc)).sub continuous_const)
  obtain ⟨x, hx, hbud⟩ := joint_fixed_point hfp lo hi hlh F B hF hB
  have heq := hbox (μ (w x)) (hμL _) (hμU _) (p x) x.property.1.1 hx
  refine ⟨w x, p x, heq, ?_⟩
  intro hω
  apply hbud
  unfold B budgetResidual
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro n _
  have hclear : ∑ h, c x h n = M.resources n := heq.2.2 n
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hclear, hω, sub_self, mul_zero]

/-- Lemma 2, conditional only on the generic finite-dimensional Brouwer
theorem. All demand and compact price bounds are derived. -/
theorem finite_clearing_of_brouwer (M : FiniteEconomy H N) (hfp : PriceBrouwer N H) :
    ∃ p c, IsFiniteClearing M p c := by
  letI := M.households_nonempty
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ M.mu Finset.univ_nonempty
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ M.mu Finset.univ_nonempty
  let μ : PriceDomain H := ⟨M.mu, M.mu_pos⟩
  obtain ⟨_, p, hp, _⟩ := finite_price_and_weight M hfp (fun _ => μ) continuous_const
    _ _ (M.mu_pos i) (M.mu_pos j) (fun _ h => hmin h (Finset.mem_univ h))
    (fun _ h => hmax h (Finset.mem_univ h)) (fun _ _ => 0)
  exact ⟨p.val, demand M p, hp⟩

end MarkovEquilibrium.FinitePrimitives
