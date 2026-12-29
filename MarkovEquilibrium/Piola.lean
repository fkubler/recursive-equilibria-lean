import Mathlib

/-! A compactly supported coordinate forces the integral of the Jacobian determinant
to vanish. The proof pairs opposite terms in the divergence of a cofactor row. -/

open MeasureTheory Finset Equiv Equiv.Perm
open scoped ContDiff

noncomputable section
namespace MarkovEquilibrium.Degree
variable {N : Type*} [Fintype N]
namespace Piola
variable [DecidableEq N]

local notation "ε " σ:arg => ((sign σ : ℤ) : ℝ)

/-- The two permutations assigning the same two columns to rows i and j with
opposite orientations contribute opposite mixed derivatives. -/
private lemma cancel (i : N) (a : N → N → ℝ) (b : N → N → N → ℝ)
    (hb : ∀ j k l, b j k l = b j l k) :
    (∑ σ : Perm N, ε σ * (∑ j ∈ univ.erase i,
      (∏ k ∈ (univ.erase i).erase j, a k (σ k)) * b j (σ j) (σ i))) = 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij := (mem_erase.mp hj).1.symm
  refine sum_involution (fun σ _ => σ * Equiv.swap i j) ?_
      (fun σ _ _ => (not_congr mul_swap_eq_iff).mpr hij) (fun _ _ => mem_univ _)
      (fun σ _ => mul_swap_involutive i j σ)
  intro σ _
  have hp : (∏ k ∈ (univ.erase i).erase j, a k ((σ * Equiv.swap i j) k)) =
      ∏ k ∈ (univ.erase i).erase j, a k (σ k) := by
    refine prod_congr rfl fun k hk => ?_
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne
      (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
  rw [hp, hb j (σ j) (σ i)]
  simp [sign_swap hij, -sign_swap']

def e (k : N) : N → ℝ := fun j => if j = k then 1 else 0

def J (f : (N → ℝ) → (N → ℝ)) (j k : N) (x : N → ℝ) :=
  fderiv ℝ (fun y => f y j) x (e k)

def C (f : (N → ℝ) → (N → ℝ)) (i : N) (σ : Perm N) (x : N → ℝ) :=
  ∏ j ∈ univ.erase i, J f j (σ j) x

variable {f : (N → ℝ) → (N → ℝ)}

lemma expand (hf : ContDiff ℝ ∞ f) (i : N) (x : N → ℝ) :
    (fderiv ℝ f x).det = ∑ σ : Perm N, ε σ * (C f i σ x * J f i (σ i) x) := by
  change LinearMap.det (fderiv ℝ f x).toLinearMap = _
  rw [← LinearMap.det_toMatrix', ← Matrix.det_transpose, Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  unfold C
  rw [prod_erase_mul _ _ (mem_univ i)]
  refine congrArg (fun t => ε σ * t) (prod_congr rfl fun j _ => ?_)
  rw [Matrix.transpose_apply, LinearMap.toMatrix'_apply, J,
    (hasFDerivAt_pi'.mp (hf.differentiable (by simp) x).hasFDerivAt j).fderiv]
  rfl

private lemma smoothJ (hf : ContDiff ℝ ∞ f) (j k : N) : ContDiff ℝ 1 (J f j k) :=
  ((contDiff_pi.mp hf j).fderiv_right (m := 1) (by norm_cast)).clm_apply contDiff_const

lemma smoothC (hf : ContDiff ℝ ∞ f) (i : N) (σ : Perm N) : ContDiff ℝ 1 (C f i σ) :=
  contDiff_prod (f := fun j => J f j (σ j)) (fun j _ => smoothJ hf j _)

private lemma mixed (hf : ContDiff ℝ ∞ f) (x : N → ℝ) (j k l : N) :
    fderiv ℝ (J f j k) x (e l) = fderiv ℝ (J f j l) x (e k) := by
  have hj : ContDiff ℝ ∞ (fun y => f y j) := contDiff_pi.mp hf j
  have hd := (hj.fderiv_right (m := 1) (by norm_cast)).differentiable le_rfl x
  unfold J
  rw [fderiv_clm_apply hd (differentiableAt_const (e k)),
      fderiv_clm_apply hd (differentiableAt_const (e l))]
  simpa using (hj.contDiffAt (x := x)).isSymmSndFDerivAt (by simp; norm_cast) |>.eq (e l) (e k)

private lemma divergence (hf : ContDiff ℝ ∞ f) (i : N) (x : N → ℝ) :
    (∑ σ : Perm N, ε σ * fderiv ℝ (C f i σ) x (e (σ i))) = 0 := by
  refine Eq.trans ?_ (cancel i (fun j k => J f j k x)
    (fun j k l => fderiv ℝ (J f j k) x (e l)) (mixed hf x))
  refine sum_congr rfl fun σ _ => ?_
  unfold C
  rw [fderiv_finset_prod (g := fun j => J f j (σ j)) (u := univ.erase i)
    (fun j _ => (smoothJ hf j _).differentiable le_rfl x)]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

end Piola

open Piola

/-- Jacobian integral of a smooth map with a compactly supported coordinate. -/
theorem integral_det_zero (f : (N → ℝ) → (N → ℝ)) (hf : ContDiff ℝ ∞ f)
    (i : N) (hi : HasCompactSupport (fun x => f x i)) :
    (∫ x, (fderiv ℝ f x).det) = 0 := by
  classical
  have h : ContDiff ℝ ∞ (fun x => f x i) := contDiff_pi.mp hf i
  have hiJ (σ : Perm N) : Integrable (fun x => C f i σ x * J f i (σ i) x) :=
    ((smoothC hf i σ).continuous.mul (smoothJ hf i _).continuous).integrable_of_hasCompactSupport
      (hi.fderiv_apply (𝕜 := ℝ) (e (σ i))).mul_left
  have hiC (σ : Perm N) :
      Integrable (fun x => fderiv ℝ (C f i σ) x (e (σ i)) * f x i) :=
    ((((smoothC hf i σ).continuous_fderiv le_rfl).clm_apply continuous_const).mul
      h.continuous).integrable_of_hasCompactSupport hi.mul_left
  simp_rw [expand hf i]
  rw [integral_finset_sum _ (fun σ _ => (hiJ σ).const_mul _)]
  calc
    _ = - ∑ σ : Perm N, ∫ x, ((sign σ : ℤ) : ℝ) *
        (fderiv ℝ (C f i σ) x (e (σ i)) * f x i) := by
      rw [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun σ _ => ?_
      have h0 : Integrable (fun x => C f i σ x * f x i) :=
        ((smoothC hf i σ).continuous.mul h.continuous).integrable_of_hasCompactSupport hi.mul_left
      unfold J
      rw [integral_const_mul, integral_const_mul,
          integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hiC σ) (hiJ σ) h0
            ((smoothC hf i σ).differentiable le_rfl) (h.differentiable (by simp)), mul_neg]
    _ = 0 := by
      rw [← integral_finset_sum _ (fun σ _ => (hiC σ).const_mul _)]
      simp_rw [← mul_assoc, ← Finset.sum_mul, divergence hf i, zero_mul]
      simp

end MarkovEquilibrium.Degree
