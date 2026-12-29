import Mathlib

/-!
# A localizing density with a Jacobian primitive

Use a product of derivatives of one-dimensional smooth transitions.
This realizes the localized signed Jacobian as an ordinary Jacobian,
so the comparison of compact changes applies without a boundary term.
-/

noncomputable section
namespace MarkovEquilibrium.Degree
open Filter Topology Set MeasureTheory Metric
open scoped ContDiff

private theorem transition {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, δ ≤ ‖x‖ → deriv φ x = 0) ∧
      (∫ x, deriv φ x) = 1 := by
  let φ := fun x : ℝ => Real.smoothTransition (x / (δ / 2))
  have h : ContDiff ℝ ∞ φ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)
  have hd : 0 < δ / 2 := half_pos hδ
  have hlo (x : ℝ) (hx : x ≤ 0) : φ x = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hd.le)
  have hhi (x : ℝ) (hx : δ / 2 ≤ x) : φ x = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr hx)
  have hz (x : ℝ) (hx : δ ≤ ‖x‖) : deriv φ x = 0 := by
    rw [Real.norm_eq_abs, le_abs] at hx
    rcases hx with h₁ | h₁
    · have he : φ =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [lt_mem_nhds (show δ / 2 < x by linarith)] with y hy using hhi _ (le_of_lt hy)
      rw [he.deriv_eq, deriv_const]
    · have he : φ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [gt_mem_nhds (show x < 0 by linarith)] with y hy using hlo _ (le_of_lt hy)
      rw [he.deriv_eq, deriv_const]
  have hc : HasCompactSupport (deriv φ) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) δ)
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_gt (fun he => hx (hz x he.le))
  have hbot : Tendsto φ atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun x hx => (hlo x hx).symm)
  have htop : Tendsto φ atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (δ / 2)).mono fun x hx => (hhi x hx).symm)
  refine ⟨φ, h, hz, ?_⟩
  simpa only [sub_zero] using integral_of_hasDerivAt_of_tendsto
    (fun x => ((h.differentiable (by simp)) x).hasDerivAt)
    ((h.continuous_deriv (by simp)).integrable_of_hasCompactSupport hc) hbot htop

variable {N : Type*} [Fintype N]

/-- In the derivative matrix, postcomposition with this coordinate map
multiplies row i by the scalar derivative at the i-th output. -/
private theorem coordinate_det (φ : ℝ → ℝ) (h : ContDiff ℝ ∞ φ)
    (F : (N → ℝ) → (N → ℝ)) (hf : ContDiff ℝ ∞ F) (x : N → ℝ) :
    (fderiv ℝ (fun z i => φ (F z i)) x).det =
      (∏ i, deriv φ (F x i)) * (fderiv ℝ F x).det := by
  classical
  let A := fderiv ℝ F x
  let w := fun i => deriv φ (F x i)
  let P : N → (N → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  let B := ContinuousLinearMap.pi (fun i => w i • (P i).comp A)
  have hd : HasFDerivAt (fun z i => φ (F z i)) B x := by
    apply hasFDerivAt_pi.mpr
    intro i
    exact ((h.differentiable (by simp)) (F x i)).hasDerivAt.comp_hasFDerivAt x
      ((P i).hasFDerivAt.comp x ((hf.differentiable (by simp)) x).hasFDerivAt)
  have hm : LinearMap.toMatrix' B.toLinearMap =
      Matrix.diagonal w * LinearMap.toMatrix' A.toLinearMap := by
    ext i j
    rw [Matrix.diagonal_mul, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
    rfl
  rw [hd.fderiv]
  change LinearMap.det B.toLinearMap = _ * LinearMap.det A.toLinearMap
  rw [← LinearMap.det_toMatrix', hm, Matrix.det_mul, Matrix.det_diagonal,
    LinearMap.det_toMatrix']

theorem density (N : Type*) [Fintype N] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ρ : (N → ℝ) → ℝ) (Φ : (N → ℝ) → (N → ℝ)), Continuous ρ ∧
      (∀ y, δ ≤ ‖y‖ → ρ y = 0) ∧ (∫ y, ρ y) = 1 ∧ ContDiff ℝ ∞ Φ ∧
      ∀ F : (N → ℝ) → (N → ℝ), ContDiff ℝ ∞ F → ∀ x,
        (fderiv ℝ (Φ ∘ F) x).det = ρ (F x) * (fderiv ℝ F x).det := by
  obtain ⟨φ, h, hz, hi⟩ := transition hδ
  refine ⟨fun y => ∏ i, deriv φ (y i), fun y i => φ (y i), ?_, ?_, ?_, ?_,
    coordinate_det φ h⟩
  · exact continuous_finset_prod _ fun i _ => (h.continuous_deriv (by simp)).comp
      (continuous_apply i)
  · intro y hy
    have hi := (mt (pi_norm_lt_iff (x := y) hδ).mpr (not_lt.mpr hy))
    push_neg at hi
    obtain ⟨i, hi⟩ := hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hz _ hi)
  · rw [integral_fintype_prod_eq_pow N (deriv φ), hi, one_pow]
  · exact contDiff_pi.mpr fun i => h.comp (contDiff_pi.mp contDiff_id i)

end MarkovEquilibrium.Degree
