import MarkovEquilibrium.DegreeApprox
import MarkovEquilibrium.DegreeLocal
import MarkovEquilibrium.DegreeDefinitions

/-!
# Smooth regular representatives for maps with compact zero set

Normalize the map by a continuous positive scalar so that its norm is one
outside a ball. Approximate the normalized map smoothly and translate by a
small regular value. The straight-line homotopy from the original map stays
nonzero outside the ball.
-/

noncomputable section
namespace MarkovEquilibrium.Degree
open MarkovEquilibrium.FinitePrimitives
open Metric Set
open scoped ContDiff

/-- A segment starting at a nonzero vector avoids zero if its other
endpoint is less than one unit from the initial direction. -/
private theorem segment_avoids_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : 0 < ‖x‖) (hy : dist y (‖x‖⁻¹ • x) < 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • x + t • y ≠ 0 := by
  intro heq
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, sub_zero, one_smul, zero_smul, add_zero] at heq
    exact (norm_pos_iff.mp hx) heq
  have hid : t • (‖x‖⁻¹ • x - y) = ((1 - t) + t * ‖x‖⁻¹) • x := by
    rw [smul_sub, smul_smul, add_smul, eq_neg_of_add_eq_zero_left heq]
    abel
  have hlt : ‖t • (‖x‖⁻¹ • x - y)‖ < t := by
    rw [dist_comm, dist_eq_norm] at hy
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h]
    exact mul_lt_of_lt_one_right h hy
  have hnn := sub_nonneg.mpr ht.2
  rw [hid, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul,
    mul_assoc, inv_mul_cancel₀ hx.ne', mul_one] at hlt
  exact (not_lt_of_ge (le_add_of_nonneg_left (mul_nonneg hnn hx.le))) hlt

/-- Every continuous map with compact zero set is joined by a compact-zero
homotopy to a map for which zero is a regular value. -/
theorem regular_representative {N : Type*} [Fintype N] (F : (N → ℝ) → (N → ℝ))
    (hc : Continuous F) (hk : IsCompact {x | F x = 0}) :
    ∃ G, CompactZeroHomotopy F G ∧ RegularZeros G := by
  obtain ⟨R, hR⟩ := hk.isBounded.subset_ball (0 : N → ℝ)
  let d (x : N → ℝ) := max (R - ‖x‖) ‖F x‖
  have hd (x : N → ℝ) : 0 < d x := by
    by_cases h : F x = 0
    · have hx : ‖x‖ < R := by simpa using (hR (show x ∈ {x | F x = 0} from h))
      exact (sub_pos.mpr hx).trans_le (le_max_left _ _)
    · exact (norm_pos_iff.mpr h).trans_le (le_max_right _ _)
  let A (x : N → ℝ) := (d x)⁻¹ • F x
  have hdcont : Continuous d :=
    (continuous_const.sub continuous_norm).max hc.norm
  have ha : Continuous A := (hdcont.inv₀ (fun x => (hd x).ne')).smul hc
  obtain ⟨B, hb, hba⟩ := smooth_approximation A ha (by norm_num : (0 : ℝ) < 1/4)
  obtain ⟨y, hy, hreg⟩ := regular_value B hb (by norm_num : (0 : ℝ) < 1/4)
  let G (x : N → ℝ) := B x - y
  have hg : ContDiff ℝ ∞ G := hb.sub contDiff_const
  have hga (x : N → ℝ) : dist (G x) (A x) < 1 := by
    have hx : dist (G x) (B x) = ‖y‖ := by
      rw [dist_eq_norm, show G x - B x = -y by unfold G; abel, norm_neg]
    exact (dist_triangle (G x) (B x) (A x)).trans_lt (by linarith [hba x])
  refine ⟨G, ?_, ?_⟩
  · let H (w : ℝ × (N → ℝ)) := (1 - w.1) • F w.2 + w.1 • G w.2
    have hcont : Continuous H :=
      ((continuous_const.sub continuous_fst).smul (hc.comp continuous_snd)).add
        (continuous_fst.smul (hg.continuous.comp continuous_snd))
    refine ⟨H, hcont, fun x => by simp [H], fun x => by simp [H],
      closedBall (0 : N → ℝ) R, isCompact_closedBall _ _, ?_⟩
    intro t ht x hx
    by_contra h
    have hr : R < ‖x‖ := by simpa using h
    have hdx : d x = ‖F x‖ :=
      max_eq_right ((sub_nonpos.mpr hr.le).trans (norm_nonneg _))
    have hfx : 0 < ‖F x‖ := hdx ▸ hd x
    exact segment_avoids_zero hfx (by simpa only [A, hdx] using hga x) ht hx
  · intro x hx
    refine ⟨hg.hasStrictFDerivAt (by simp), ?_⟩
    have heq : fderiv ℝ G x = fderiv ℝ B x := by
      exact (((hb.differentiable (by simp)) x).hasFDerivAt.sub_const y).fderiv
    unfold jacDet
    rw [heq]
    exact hreg x (sub_eq_zero.mp hx)

end MarkovEquilibrium.Degree

