import MarkovEquilibrium.CES

/-!
# Global monotonicity of a fixed CES block

The local CES quadratic form is integrated by the mean value theorem along
a positive line segment in square-root prices. No branch-constancy assumption
is used in this fixed-block calculation.
-/

noncomputable section
open scoped BigOperators

namespace MarkovEquilibrium.CES
open FiniteMarket

variable {ι : Type*} [Fintype ι]

theorem income_pos_of_positive_endowment (e p : ι → ℝ)
    (he : ∀ i, 0 ≤ e i) (hp : ∀ i, 0 < p i) (hepos : ∃ i, 0 < e i) :
    0 < income e p := by
  obtain ⟨i, hi⟩ := hepos
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (he j))
    ⟨i, Finset.mem_univ i, mul_pos (hp i) hi⟩

/-- Translate the derivative-at-zero CES calculation to an arbitrary point
on an affine square-root-price path. -/
theorem hasDerivAt_boundResidual_path
    (σ : ℝ) (b e y u : ι → ℝ) (t : ℝ)
    (hpos : ∀ i, 0 < y i + t * u i)
    (hI : income e (fun i => (y i + t * u i) ^ 2) ≠ 0)
    (hZ : denominator σ b (fun i => (y i + t * u i) ^ 2) ≠ 0) :
    HasDerivAt
      (fun r : ℝ => ∑ i, u i * boundResidual σ b e (fun j => y j + r * u j) i)
      (blockQuadraticForm (income e (fun j => (y j + t * u j) ^ 2)) σ
        (expenditureShare σ b (fun j => (y j + t * u j) ^ 2))
        (incomeShare e (fun j => (y j + t * u j) ^ 2))
        (fun j => u j / (y j + t * u j))) t := by
  have h0 := hasDerivAt_boundResidual_quadratic σ b e (fun i => y i + t * u i) u
    hpos hI hZ
  have h0' : HasDerivAt
      (fun r : ℝ => ∑ i, u i * boundResidual σ b e
        (fun j => (y j + t * u j) + r * u j) i)
      (blockQuadraticForm (income e (fun j => (y j + t * u j) ^ 2)) σ
        (expenditureShare σ b (fun j => (y j + t * u j) ^ 2))
        (incomeShare e (fun j => (y j + t * u j) ^ 2))
        (fun j => u j / (y j + t * u j))) (t - t) := by
    simpa only [sub_self] using h0
  have htranslated := HasDerivAt.comp_sub_const t t h0'
  have hcoords (r : ℝ) : (fun j => y j + r * u j) =
      (fun j => (y j + t * u j) + (r - t) * u j) := by
    funext j
    ring
  convert htranslated using 1
  funext r
  rw [← hcoords r]

omit [Fintype ι] in
theorem affine_positive (x y : ι → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    0 < y i + t * (x i - y i) := by
  rw [show y i + t * (x i - y i) = (1 - t) * y i + t * x i by ring]
  rcases lt_or_eq_of_le ht.2 with ht1 | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht1) (hy i))
      (mul_nonneg ht.1 (hx i).le)
  · simpa using hx i

/-- The directional scalar residual of a bound block is nondecreasing along
the whole positive segment when `σ ≥ 1/2`. -/
theorem boundResidual_path_monotone
    (σ : ℝ) (b e x y : ι → ℝ) (hσ : 1 / 2 ≤ σ)
    (hb : ∀ i, 0 < b i) (he : ∀ i, 0 ≤ e i) (hepos : ∃ i, 0 < e i)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    MonotoneOn
      (fun t : ℝ => ∑ i, (x i - y i) *
        boundResidual σ b e (fun j => y j + t * (x j - y j)) i)
      (Set.Icc (0 : ℝ) 1) := by
  haveI : Nonempty ι := ⟨Classical.choose hepos⟩
  let u : ι → ℝ := fun i => x i - y i
  let X : ℝ → ι → ℝ := fun t i => y i + t * u i
  let F : ℝ → ℝ := fun t => ∑ i, u i * boundResidual σ b e (X t) i
  let Q : ℝ → ℝ := fun t =>
    blockQuadraticForm (income e (fun j => (X t j) ^ 2)) σ
      (expenditureShare σ b (fun j => (X t j) ^ 2))
      (incomeShare e (fun j => (X t j) ^ 2)) (fun j => u j / X t j)
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < X t i :=
    fun t ht i => affine_positive x y hx hy ht i
  have hI : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < income e (fun i => (X t i) ^ 2) :=
    fun t ht => income_pos_of_positive_endowment e _ he
      (fun i => sq_pos_of_pos (hpos t ht i)) hepos
  have hZ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < denominator σ b (fun i => (X t i) ^ 2) :=
    fun t ht => denominator_pos σ b _ hb (fun i => sq_pos_of_pos (hpos t ht i))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (Q t) t := by
    intro t ht
    exact hasDerivAt_boundResidual_path σ b e y u t (hpos t ht)
      (ne_of_gt (hI t ht)) (ne_of_gt (hZ t ht))
  have hQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Q t := by
    intro t ht
    have hquad := boundResidual_quadratic_nonneg σ b e (X t) u hσ hb he
      (hpos t ht) (hI t ht)
    rw [(hasDerivAt_boundResidual_quadratic σ b e (X t) u (hpos t ht)
      (ne_of_gt (hI t ht)) (ne_of_gt (hZ t ht))).deriv] at hquad
    exact hquad
  change MonotoneOn F (Set.Icc (0 : ℝ) 1)
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro t ht
    exact (hderiv t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hderiv t (interior_subset ht)).deriv]
    exact hQ t (interior_subset ht)

/-- The integrated fixed-block monotonicity inequality in square-root prices. -/
theorem boundResidual_monotone
    (σ : ℝ) (b e x y : ι → ℝ) (hσ : 1 / 2 ≤ σ)
    (hb : ∀ i, 0 < b i) (he : ∀ i, 0 ≤ e i) (hepos : ∃ i, 0 < e i)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    0 ≤ ∑ i, (x i - y i) * (boundResidual σ b e x i - boundResidual σ b e y i) := by
  have hm := boundResidual_path_monotone σ b e x y hσ hb he hepos hx hy
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
    (show (0 : ℝ) ≤ 1 by norm_num)
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at hm
  simpa only [mul_sub, Finset.sum_sub_distrib] using sub_nonneg.mpr hm

end MarkovEquilibrium.CES
