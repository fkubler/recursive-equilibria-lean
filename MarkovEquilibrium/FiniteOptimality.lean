import MarkovEquilibrium.FiniteEnergy
import MarkovEquilibrium.Compatibility

/-! KKT sufficiency and uniqueness for the model's actual CRRA objective. -/

noncomputable section
open scoped BigOperators
open Set
attribute [local instance] Classical.propDecidable

namespace MarkovEquilibrium.FinitePrimitives
open Model Compatibility

theorem realUtility_strictConcaveOn {g : ℝ} (hg : 0 < g) :
    StrictConcaveOn ℝ (Ioi 0) (realUtility g) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi (0 : ℝ))
  · exact fun x hx => (hasDerivAt_realUtility (g := g) hx).continuousAt.continuousWithinAt
  · intro x hx y hy hxy
    have hx' : 0 < x := interior_subset hx
    have hy' : 0 < y := interior_subset hy
    rw [(hasDerivAt_realUtility (g := g) hx').deriv,
      (hasDerivAt_realUtility (g := g) hy').deriv]
    exact Real.rpow_lt_rpow_of_neg hx' hxy (neg_neg_of_pos hg)

theorem realUtility_tangent_strict_pos {g x y : ℝ} (hg : 0 < g)
    (hx : 0 < x) (hy : 0 < y) (hne : y ≠ x) :
    realUtility g y < realUtility g x + Real.rpow x (-g) * (y - x) := by
  have hs := realUtility_strictConcaveOn hg
  rcases lt_or_gt_of_ne hne with hyx | hxy
  · have h := hs.lt_slope_of_hasDerivAt hy hx hyx (hasDerivAt_realUtility (g := g) hx)
    rw [slope_def_field] at h
    have hm := (lt_div_iff₀ (sub_pos.mpr hyx)).mp h
    nlinarith
  · have h := hs.slope_lt_of_hasDerivAt hx hy hxy (hasDerivAt_realUtility (g := g) hx)
    rw [slope_def_field] at h
    have hm := (div_lt_iff₀ (sub_pos.mpr hxy)).mp h
    nlinarith

theorem realUtility_tangent_zero {g x : ℝ} (hg : 0 < g) (hg1 : g < 1) (hx : 0 < x) :
    realUtility g 0 < realUtility g x + Real.rpow x (-g) * (0 - x) := by
  have hden : 0 < 1 - g := sub_pos.mpr hg1
  have hzero : realUtility g 0 = 0 := by
    simp [realUtility, ne_of_lt hg1, Real.zero_rpow hden.ne']
  rw [hzero]
  have hpow : x ^ (-g) * x = x ^ (1 - g) := by
    rw [show 1 - g = -g + 1 by ring, Real.rpow_add_one hx.ne']
  have hval : realUtility g x = x ^ (1 - g) / (1 - g) := by
    simp only [realUtility, if_neg (ne_of_lt hg1)]
    rfl
  rw [hval]
  change 0 < x ^ (1 - g) / (1 - g) + x ^ (-g) * (0 - x)
  simp only [zero_sub, mul_neg, hpow]
  have hlt : x ^ (1 - g) < x ^ (1 - g) / (1 - g) := by
    apply (lt_div_iff₀ hden).mpr
    have hpos := mul_pos (Real.rpow_pos_of_pos hx (1 - g)) hg
    nlinarith
  linarith

theorem realUtility_tangent_strict {g x y : ℝ} (hg : 0 < g)
    (hx : 0 < x) (hy : 0 ≤ y) (hfinite : g < 1 ∨ 0 < y) (hne : y ≠ x) :
    realUtility g y < realUtility g x + Real.rpow x (-g) * (y - x) := by
  rcases eq_or_lt_of_le hy with hy0 | hypos
  · rw [← hy0]
    exact realUtility_tangent_zero hg (hfinite.resolve_right (by linarith)) hx
  · exact realUtility_tangent_strict_pos hg hx hypos hne

theorem realUtility_tangent {g x y : ℝ} (hg : 0 < g)
    (hx : 0 < x) (hy : 0 ≤ y) (hfinite : g < 1 ∨ 0 < y) :
    realUtility g y ≤ realUtility g x + Real.rpow x (-g) * (y - x) := by
  by_cases he : y = x
  · simp [he]
  · exact (realUtility_tangent_strict hg hx hy hfinite he).le

variable {H N : Type*} [Fintype H] [Fintype N]

theorem finiteKKT_supporting_budget (M : FiniteEconomy H N)
    (p : N → ℝ) (c nu : H → N → ℝ) (hc : FiniteKKT M p c nu)
    (h : H) (d : N → ℝ) (hd : FiniteFeasible M h p d) :
    (∑ n, (M.a h n * Real.rpow (c h n) (-M.gamma h) - M.mu h * p n) *
      (d n - c h n)) ≤ 0 := by
  have he : (∑ n, (M.a h n * Real.rpow (c h n) (-M.gamma h) - M.mu h * p n) *
      (d n - c h n)) = -(∑ v, nu h v * finiteWealth M h p d v) := by
    calc
      _ = -(∑ n, (∑ v, if M.tree.Ancestor v n then nu h v else 0) *
          (p n * (d n - c h n))) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro n _
        rw [hc.2.2.2.2.2.1 h n]
        unfold effectiveQ
        ring
      _ = _ := by
        rw [multiplier_budget_pairing]
        congr 1
        apply Finset.sum_congr rfl
        intro v _
        rw [mul_sub, hc.2.2.2.2.2.2 h v, sub_zero]
  rw [he]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun v _ => mul_nonneg (hc.2.2.2.1 h v) (hd.2 v))

def realAuxiliaryObjective (M : FiniteEconomy H N) (h : H) (p c : N → ℝ) : ℝ :=
  (∑ n, M.a h n * realUtility (M.gamma h) (c n)) - M.mu h * ∑ n, p n * c n

theorem realAuxiliaryObjective_diff (M : FiniteEconomy H N) (h : H) (p c d : N → ℝ) :
    realAuxiliaryObjective M h p d - realAuxiliaryObjective M h p c =
      ∑ n, (M.a h n * (realUtility (M.gamma h) (d n) - realUtility (M.gamma h) (c n)) -
        M.mu h * p n * (d n - c n)) := by
  unfold realAuxiliaryObjective
  simp only [mul_sub, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem finiteKKT_real_objective_strict (M : FiniteEconomy H N)
    (p : N → ℝ) (c nu : H → N → ℝ) (hc : FiniteKKT M p c nu)
    (h : H) (d : N → ℝ) (hd : FiniteFeasible M h p d)
    (hfinite : ∀ n, M.gamma h < 1 ∨ 0 < d n) (hne : d ≠ c h) :
    realAuxiliaryObjective M h p d < realAuxiliaryObjective M h p (c h) := by
  have hpoint : ∀ n,
      M.a h n * (realUtility (M.gamma h) (d n) - realUtility (M.gamma h) (c h n)) -
        M.mu h * p n * (d n - c h n) ≤
      (M.a h n * Real.rpow (c h n) (-M.gamma h) - M.mu h * p n) * (d n - c h n) := by
    intro n
    have hu := mul_le_mul_of_nonneg_left
      (realUtility_tangent (M.gamma_pos h) (hc.2.1 h n) (hd.1 n) (hfinite n)) (M.a_pos h n).le
    nlinarith
  obtain ⟨n, hn⟩ : ∃ n, d n ≠ c h n := Function.ne_iff.mp hne
  have hstrict :
      M.a h n * (realUtility (M.gamma h) (d n) - realUtility (M.gamma h) (c h n)) -
        M.mu h * p n * (d n - c h n) <
      (M.a h n * Real.rpow (c h n) (-M.gamma h) - M.mu h * p n) * (d n - c h n) := by
    have hu := mul_lt_mul_of_pos_left
      (realUtility_tangent_strict (M.gamma_pos h) (hc.2.1 h n) (hd.1 n) (hfinite n) hn)
      (M.a_pos h n)
    nlinarith
  have hsum := Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ) => hpoint j)
    ⟨n, Finset.mem_univ n, hstrict⟩
  rw [← realAuxiliaryObjective_diff] at hsum
  have hbudget := finiteKKT_supporting_budget M p c nu hc h d hd
  linarith

theorem utility_eq_real_if_finite {g x : ℝ} (hx : 0 ≤ x) (hfinite : g < 1 ∨ 0 < x) :
    utility g x = (realUtility g x : EReal) := by
  rcases eq_or_lt_of_le hx with hx0 | hxpos
  · have hg := hfinite.resolve_right (by linarith)
    rw [← hx0]
    simp [utility, realUtility, hg, ne_of_lt hg, Real.zero_rpow (sub_pos.mpr hg).ne']
  · exact utility_eq_real hxpos

theorem auxiliaryObjective_eq_real (M : FiniteEconomy H N) (h : H) (p d : N → ℝ)
    (hd : ∀ n, 0 ≤ d n) (hfinite : ∀ n, M.gamma h < 1 ∨ 0 < d n) :
    auxiliaryObjective M h p d = (realAuxiliaryObjective M h p d : EReal) := by
  have hs : (∑ n, (M.a h n : EReal) * utility (M.gamma h) (d n)) =
      ((∑ n, M.a h n * realUtility (M.gamma h) (d n) : ℝ) : EReal) := by
    simp_rw [utility_eq_real_if_finite (hd _) (hfinite _), ← EReal.coe_mul]
    exact (map_sum realToEReal (fun n => M.a h n * realUtility (M.gamma h) (d n)) Finset.univ).symm
  unfold auxiliaryObjective realAuxiliaryObjective
  rw [hs, EReal.coe_sub]

theorem auxiliaryObjective_bot_of_not_finite (M : FiniteEconomy H N) (h : H)
    (p d : N → ℝ) (hd : ∀ n, 0 ≤ d n)
    (hfinite : ¬ ∀ n, M.gamma h < 1 ∨ 0 < d n) : auxiliaryObjective M h p d = ⊥ := by
  push_neg at hfinite
  obtain ⟨n, hg, hn⟩ := hfinite
  have hzero : d n = 0 := le_antisymm hn (hd n)
  have hterm : (M.a h n : EReal) * utility (M.gamma h) (d n) = ⊥ := by
    simp only [hzero, utility, le_refl, ↓reduceIte, not_lt.mpr hg]
    exact EReal.coe_mul_bot_of_pos (M.a_pos h n)
  have hs : (∑ k, (M.a h k : EReal) * utility (M.gamma h) (d k)) = ⊥ :=
    WithBot.sum_eq_bot_iff.mpr ⟨n, Finset.mem_univ n, hterm⟩
  simp only [auxiliaryObjective, hs, EReal.bot_sub]

theorem finiteKKT_objective_strict (M : FiniteEconomy H N)
    (p : N → ℝ) (c nu : H → N → ℝ) (hc : FiniteKKT M p c nu)
    (h : H) (d : N → ℝ) (hd : FiniteFeasible M h p d) (hne : d ≠ c h) :
    auxiliaryObjective M h p d < auxiliaryObjective M h p (c h) := by
  rw [auxiliaryObjective_eq_real M h p (c h) (fun n => (hc.2.1 h n).le)
    (fun n => Or.inr (hc.2.1 h n))]
  by_cases hfinite : ∀ n, M.gamma h < 1 ∨ 0 < d n
  · rw [auxiliaryObjective_eq_real M h p d hd.1 hfinite]
    exact EReal.coe_lt_coe_iff.mpr (finiteKKT_real_objective_strict M p c nu hc h d hd hfinite hne)
  · rw [auxiliaryObjective_bot_of_not_finite M h p d hd.1 hfinite]
    exact EReal.bot_lt_coe _

/-- Positive finite KKT solutions solve the actual optimization problem,
including competitors with zero consumption and extended-real utility. -/
theorem finiteKKT_isAuxiliaryDemand (M : FiniteEconomy H N)
    (p : N → ℝ) (c nu : H → N → ℝ) (hc : FiniteKKT M p c nu) (h : H) :
    IsAuxiliaryDemand M h p (c h) := by
  refine ⟨hc.2.2.1 h, ?_⟩
  intro d hd
  by_cases he : d = c h
  · rw [he]
  · exact (finiteKKT_objective_strict M p c nu hc h d hd he).le

/-- Every optimizer equals the KKT demand. No optimality-to-KKT premise is
assumed; the strict supporting inequality proves this implication. -/
theorem auxiliaryDemand_eq_KKT (M : FiniteEconomy H N)
    (p : N → ℝ) (c nu : H → N → ℝ) (hc : FiniteKKT M p c nu)
    (h : H) (d : N → ℝ) (hd : IsAuxiliaryDemand M h p d) : d = c h := by
  by_contra hne
  have hstrict := finiteKKT_objective_strict M p c nu hc h d hd.1 hne
  exact (not_lt_of_ge (hd.2 (c h) (hc.2.2.1 h))) hstrict

theorem auxiliary_profile_has_KKT (M : FiniteEconomy H N) (hex : FiniteKKTExistence M)
    (p : PriceDomain N) (d : H → N → ℝ) (hd : ∀ h, IsAuxiliaryDemand M h p.val (d h)) :
    ∃ nu, FiniteKKT M p.val d nu := by
  obtain ⟨c, nu, hc⟩ := hex p
  have he : d = c := funext fun h => auxiliaryDemand_eq_KKT M p.val c nu hc h (d h) (hd h)
  exact ⟨nu, he.symm ▸ hc⟩

/-- Uniqueness of the actual optimization-defined finite competitive
auxiliary clearing price and allocation. -/
theorem finite_clearing_unique (M : FiniteEconomy H N)
    (hex : FiniteKKTExistence M) (hgamma : ∀ h, M.gamma h ≤ 2)
    (p q : N → ℝ) (c d : H → N → ℝ)
    (hc : IsFiniteClearing M p c) (hd : IsFiniteClearing M q d) : p = q ∧ c = d := by
  obtain ⟨nu, hnu⟩ := auxiliary_profile_has_KKT M hex ⟨p, hc.1⟩ c hc.2.1
  obtain ⟨xi, hxi⟩ := auxiliary_profile_has_KKT M hex ⟨q, hd.1⟩ d hd.2.1
  exact finiteKKT_clearing_unique M hex hgamma p q c d nu xi hnu hxi hc.2.2 hd.2.2

theorem auxiliary_demand_continuous (M : FiniteEconomy H N)
    (hex : FiniteKKTExistence M) (D : PriceDomain N → H → N → ℝ)
    (hD : ∀ p h, IsAuxiliaryDemand M h p.val (D p h)) : Continuous D := by
  apply finiteKKT_demand_continuous M D
  intro p
  exact auxiliary_profile_has_KKT M hex p (D p) (hD p)

theorem auxiliary_demand_exists_unique (M : FiniteEconomy H N)
    (hex : FiniteKKTExistence M) (p : PriceDomain N) (h : H) :
    ∃! c, IsAuxiliaryDemand M h p.val c := by
  obtain ⟨c, nu, hc⟩ := hex p
  exact ⟨c h, finiteKKT_isAuxiliaryDemand M p.val c nu hc h,
    fun d hd => auxiliaryDemand_eq_KKT M p.val c nu hc h d hd⟩

end MarkovEquilibrium.FinitePrimitives
