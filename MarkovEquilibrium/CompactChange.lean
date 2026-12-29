import MarkovEquilibrium.Piola

/-! The signed Jacobian integral over a ball is unchanged by a smooth perturbation
supported strictly inside the ball. Change the coordinates one at a time. -/

open MeasureTheory Finset Equiv Equiv.Perm Filter Metric
open scoped ContDiff Topology

noncomputable section
namespace MarkovEquilibrium.Degree
variable {N : Type*} [Fintype N]

namespace Piola

private lemma equal_cofactor [DecidableEq N] {f g : (N → ℝ) → (N → ℝ)} (i : N)
    (ho : ∀ x j, j ≠ i → f x j = g x j) (σ : Perm N) (x : N → ℝ) :
    C f i σ x = C g i σ x := by
  refine prod_congr rfl fun j hj => ?_
  unfold J
  rw [show (fun y => f y j) = (fun y => g y j) from
    funext fun y => ho y j (mem_erase.mp hj).1]

private lemma single_change (f g : (N → ℝ) → (N → ℝ))
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (R : ℝ) (he : ∀ x, R ≤ ‖x‖ → f x = g x) (S : ℝ) (hs : R < S)
    (i : N) (ho : ∀ x j, j ≠ i → f x j = g x j) :
    (∫ x in ball (0 : N → ℝ) S, (fderiv ℝ f x).det) =
      ∫ x in ball (0 : N → ℝ) S, (fderiv ℝ g x).det := by
  classical
  let k (x : N → ℝ) (j : N) := if j = i then f x i - g x i else f x j
  have hk : ContDiff ℝ ∞ k := by
    refine contDiff_pi.mpr fun j => ?_
    by_cases h : j = i
    · simpa only [k, if_pos h] using (contDiff_pi.mp hf i).sub (contDiff_pi.mp hg i)
    · simpa only [k, if_neg h] using contDiff_pi.mp hf j
  have hi : HasCompactSupport (fun x => k x i) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : N → ℝ) R)
      fun x hx => ?_
    rw [mem_closedBall, dist_zero_right]
    by_contra! hxR
    exact hx (by simp [k, he x hxR.le])
  have hdet (x : N → ℝ) : (fderiv ℝ f x).det - (fderiv ℝ g x).det =
      (fderiv ℝ k x).det := by
    rw [expand hf i, expand hg i, expand hk i, ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ => ?_
    have hko : ∀ y j, j ≠ i → k y j = f y j := fun y j hj => if_neg hj
    have hki : (fun y => k y i) = (fun y => f y i - g y i) := by simp [k]
    rw [equal_cofactor i hko, ← equal_cofactor i ho, ← mul_sub, ← mul_sub]
    unfold J
    rw [hki, fderiv_sub ((contDiff_pi.mp hf i).differentiable (by simp) x)
      ((contDiff_pi.mp hg i).differentiable (by simp) x)]
    rfl
  have hiB {u : (N → ℝ) → (N → ℝ)} (hu : ContDiff ℝ ∞ u) :
      IntegrableOn (fun x => (fderiv ℝ u x).det) (ball (0 : N → ℝ) S) := by
    have hc : Continuous (fun x => (fderiv ℝ u x).det) :=
      ContinuousLinearMap.continuous_det.comp (hu.continuous_fderiv (by simp))
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : N → ℝ) S)).mono_set ball_subset_closedBall
  apply sub_eq_zero.mp
  rw [← integral_sub (hiB hf) (hiB hg)]
  simp_rw [hdet]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_det_zero k hk i hi]
  intro x hx
  rw [mem_ball, dist_zero_right, not_lt] at hx
  have heg : f =ᶠ[𝓝 x] g := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (hs.trans_le hx))]
      with y hy using he y (le_of_lt hy)
  rw [← hdet, heg.fderiv_eq, sub_self]

end Piola

/-- Two smooth maps which agree outside radius R have equal signed Jacobian
integrals over any ball with the same center and a strictly larger radius. -/
theorem compact_change (f g : (N → ℝ) → (N → ℝ))
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (R : ℝ) (he : ∀ x, R ≤ ‖x‖ → f x = g x) (S : ℝ) (hs : R < S) :
    (∫ x in Metric.ball (0 : N → ℝ) S, (fderiv ℝ f x).det) =
      ∫ x in Metric.ball (0 : N → ℝ) S, (fderiv ℝ g x).det := by
  classical
  let w (s : Finset N) (x : N → ℝ) (j : N) := if j ∈ s then f x j else g x j
  have hw (s) : ContDiff ℝ ∞ (w s) := by
    refine contDiff_pi.mpr fun j => ?_
    by_cases hj : j ∈ s
    · simpa only [w, if_pos hj] using contDiff_pi.mp hf j
    · simpa only [w, if_neg hj] using contDiff_pi.mp hg j
  have hh (s : Finset N) :
      (∫ x in ball (0 : N → ℝ) S, (fderiv ℝ (w s) x).det) =
        ∫ x in ball (0 : N → ℝ) S, (fderiv ℝ g x).det := by
    induction s using Finset.induction_on with
    | empty => simp [w]
    | @insert i s _ ih =>
      refine Eq.trans (Piola.single_change _ _ (hw (insert i s)) (hw s) R ?_ S hs i ?_) ih
      · intro x hx
        ext j
        simp [w, he x hx]
      · intro x j hj
        simp [w, hj]
  simpa [w] using hh univ

end MarkovEquilibrium.Degree
