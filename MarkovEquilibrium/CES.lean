import MarkovEquilibrium.Finite
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!+# Differentiation of the actual CES block demand

`b i` denotes the constant utility coefficient `aᵢ^σ`.  These theorems concern
a fixed block.  They do not assert that the block remains active across an
arbitrary market price change.
-/

namespace MarkovEquilibrium.CES

open Finset
open FiniteMarket

variable {ι : Type*} [Fintype ι]

noncomputable def income (e p : ι → ℝ) : ℝ := ∑ i, p i * e i

noncomputable def denominator (σ : ℝ) (b p : ι → ℝ) : ℝ :=
  ∑ i, b i * (p i) ^ (1 - σ)

noncomputable def demand (σ : ℝ) (b e p : ι → ℝ) (i : ι) : ℝ :=
  income e p * b i * (p i) ^ (-σ) / denominator σ b p

noncomputable def incomeShare (e p : ι → ℝ) (i : ι) : ℝ :=
  p i * e i / income e p

noncomputable def expenditureShare (σ : ℝ) (b p : ι → ℝ) (i : ι) : ℝ :=
  b i * (p i) ^ (1 - σ) / denominator σ b p

noncomputable def relativeChange (p dp : ι → ℝ) (i : ι) : ℝ := dp i / p i

theorem incomeShare_sum (e p : ι → ℝ) (hI : income e p ≠ 0) :
    (∑ i, incomeShare e p i) = 1 := by
  unfold incomeShare
  rw [← Finset.sum_div]
  exact div_self hI

theorem expenditureShare_sum (σ : ℝ) (b p : ι → ℝ)
    (hZ : denominator σ b p ≠ 0) :
    (∑ i, expenditureShare σ b p i) = 1 := by
  unfold expenditureShare
  rw [← Finset.sum_div]
  exact div_self hZ

omit [Fintype ι] in
theorem rpow_one_sub (p σ : ℝ) (hp : 0 < p) :
    p ^ (1 - σ) = p ^ (-σ) * p := by
  rw [show 1 - σ = -σ + 1 by ring, Real.rpow_add_one (ne_of_gt hp)]

theorem expenditureShare_eq (σ : ℝ) (b e p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hI : income e p ≠ 0)
    (hZ : denominator σ b p ≠ 0) (i : ι) :
    expenditureShare σ b p i = p i * demand σ b e p i / income e p := by
  unfold expenditureShare demand
  rw [rpow_one_sub (p i) σ (hp i)]
  field_simp [hI, hZ]
  ring

theorem income_derivative_identity (e p dp : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hI : income e p ≠ 0) :
    (∑ i, dp i * e i) =
      income e p * weightedMean (incomeShare e p) (relativeChange p dp) := by
  rw [weightedMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold incomeShare relativeChange
  field_simp [hI, ne_of_gt (hp i)]
  ring

theorem denominator_derivative_identity (σ : ℝ) (b p dp : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hZ : denominator σ b p ≠ 0) :
    (∑ i, b i * (dp i * (1 - σ) * (p i) ^ (-σ))) =
      denominator σ b p * (1 - σ) *
        weightedMean (expenditureShare σ b p) (relativeChange p dp) := by
  rw [weightedMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold expenditureShare relativeChange
  rw [rpow_one_sub (p i) σ (hp i)]
  field_simp [hZ, ne_of_gt (hp i)]
  ring

/-- Differentiate the CES formula along an arbitrary differentiable price path.
All nonzero-denominator requirements are explicit. -/
theorem hasDerivAt_demand
    (σ : ℝ) (b e : ι → ℝ) (P : ℝ → ι → ℝ) (dp : ι → ℝ)
    (hP : ∀ i, HasDerivAt (fun t => P t i) (dp i) 0)
    (hp : ∀ i, 0 < P 0 i)
    (hI : income e (P 0) ≠ 0) (hZ : denominator σ b (P 0) ≠ 0)
    (i : ι) :
    HasDerivAt (fun t => demand σ b e (P t) i)
      (demand σ b e (P 0) i *
        (weightedMean (incomeShare e (P 0)) (relativeChange (P 0) dp) -
          σ * relativeChange (P 0) dp i -
          (1 - σ) * weightedMean (expenditureShare σ b (P 0))
            (relativeChange (P 0) dp))) 0 := by
  have hId : HasDerivAt (fun t => income e (P t))
      (income e (P 0) *
        weightedMean (incomeShare e (P 0)) (relativeChange (P 0) dp)) 0 := by
    rw [← income_derivative_identity e (P 0) dp hp hI]
    unfold income
    exact HasDerivAt.sum fun j _ => (hP j).mul_const (e j)
  have hZd : HasDerivAt (fun t => denominator σ b (P t))
      (denominator σ b (P 0) * (1 - σ) *
        weightedMean (expenditureShare σ b (P 0)) (relativeChange (P 0) dp)) 0 := by
    rw [← denominator_derivative_identity σ b (P 0) dp hp hZ]
    unfold denominator
    apply HasDerivAt.sum
    intro j _
    have h := ((hP j).rpow_const (p := 1 - σ) (Or.inl (ne_of_gt (hp j)))).const_mul (b j)
    simpa only [show (1 - σ) - 1 = -σ by ring] using h
  have hpd : HasDerivAt (fun t => (P t i) ^ (-σ))
      ((-σ) * relativeChange (P 0) dp i * (P 0 i) ^ (-σ)) 0 := by
    have h := (hP i).rpow_const (p := -σ) (Or.inl (ne_of_gt (hp i)))
    convert h using 1
    rw [Real.rpow_sub_one (ne_of_gt (hp i)) (-σ)]
    unfold relativeChange
    ring
  have h := ((hId.mul_const (b i)).mul hpd).div hZd hZ
  convert h using 1
  unfold demand
  field_simp [hZ]
  ring

theorem denominator_pos [Nonempty ι] (σ : ℝ) (b p : ι → ℝ)
    (hb : ∀ i, 0 < b i) (hp : ∀ i, 0 < p i) :
    0 < denominator σ b p := by
  unfold denominator
  exact Finset.sum_pos
    (fun i _ => mul_pos (hb i) (Real.rpow_pos_of_pos (hp i) _))
    Finset.univ_nonempty

theorem incomeShare_nonneg (e p : ι → ℝ)
    (he : ∀ i, 0 ≤ e i) (hp : ∀ i, 0 < p i)
    (hI : 0 < income e p) (i : ι) : 0 ≤ incomeShare e p i := by
  exact div_nonneg (mul_nonneg (le_of_lt (hp i)) (he i)) (le_of_lt hI)

theorem expenditureShare_pos [Nonempty ι] (σ : ℝ) (b p : ι → ℝ)
    (hb : ∀ i, 0 < b i) (hp : ∀ i, 0 < p i) (i : ι) :
    0 < expenditureShare σ b p i := by
  exact div_pos (mul_pos (hb i) (Real.rpow_pos_of_pos (hp i) _))
    (denominator_pos σ b p hb hp)

noncomputable def squarePricePath (x u : ι → ℝ) (t : ℝ) : ι → ℝ :=
  fun i => (x i + t * u i) ^ 2

omit [Fintype ι] in
theorem squarePricePath_zero (x u : ι → ℝ) :
    squarePricePath x u 0 = fun i => (x i) ^ 2 := by
  funext i
  simp [squarePricePath]

omit [Fintype ι] in
theorem hasDerivAt_squarePricePath (x u : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => squarePricePath x u t i) (2 * x i * u i) 0 := by
  have h : HasDerivAt (fun t : ℝ => x i + t * u i) (u i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (x i)
  simpa [squarePricePath] using h.pow 2

omit [Fintype ι] in
theorem relativeChange_squarePrice (x u : ι → ℝ) (hx : ∀ i, 0 < x i) :
    relativeChange (fun i => (x i) ^ 2) (fun i => 2 * x i * u i) =
      fun i => 2 * (u i / x i) := by
  funext i
  unfold relativeChange
  field_simp [ne_of_gt (hx i)]
  ring

theorem weightedMean_two_mul (w v : ι → ℝ) :
    weightedMean w (fun i => 2 * v i) = 2 * weightedMean w v := by
  unfold weightedMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The actual CES directional derivative used in the finite-tree proof,
with the squared-price coordinates `pᵢ(t) = (xᵢ + t uᵢ)²`. -/
theorem hasDerivAt_demand_squarePrice
    (σ : ℝ) (b e x u : ι → ℝ) (hx : ∀ i, 0 < x i)
    (hI : income e (fun i => (x i) ^ 2) ≠ 0)
    (hZ : denominator σ b (fun i => (x i) ^ 2) ≠ 0) (i : ι) :
    HasDerivAt (fun t => demand σ b e (squarePricePath x u t) i)
      (2 * demand σ b e (fun j => (x j) ^ 2) i *
        (weightedMean (incomeShare e (fun j => (x j) ^ 2)) (fun j => u j / x j) -
          σ * (u i / x i) - (1 - σ) *
            weightedMean (expenditureShare σ b (fun j => (x j) ^ 2))
              (fun j => u j / x j))) 0 := by
  have hp : ∀ j, 0 < squarePricePath x u 0 j := by
    intro j
    rw [squarePricePath_zero]
    exact sq_pos_of_pos (hx j)
  have h := hasDerivAt_demand σ b e (squarePricePath x u)
    (fun j => 2 * x j * u j) (hasDerivAt_squarePricePath x u) hp
    (by simpa only [squarePricePath_zero] using hI)
    (by simpa only [squarePricePath_zero] using hZ) i
  rw [squarePricePath_zero, relativeChange_squarePrice x u hx] at h
  simp_rw [weightedMean_two_mul] at h
  convert h using 1
  ring

noncomputable def boundResidual (σ : ℝ) (b e x : ι → ℝ) (i : ι) : ℝ :=
  x i * (e i - demand σ b e (fun j => (x j) ^ 2) i)

/-- The exact directional quadratic form for a bound CES block. -/
theorem hasDerivAt_boundResidual_quadratic
    (σ : ℝ) (b e x u : ι → ℝ) (hx : ∀ i, 0 < x i)
    (hI : income e (fun i => (x i) ^ 2) ≠ 0)
    (hZ : denominator σ b (fun i => (x i) ^ 2) ≠ 0) :
    HasDerivAt
      (fun t : ℝ => ∑ i, u i * boundResidual σ b e (fun j => x j + t * u j) i)
      (blockQuadraticForm (income e (fun j => (x j) ^ 2)) σ
        (expenditureShare σ b (fun j => (x j) ^ 2))
        (incomeShare e (fun j => (x j) ^ 2)) (fun j => u j / x j)) 0 := by
  let p : ι → ℝ := fun j => (x j) ^ 2
  let α : ι → ℝ := expenditureShare σ b p
  let η : ι → ℝ := incomeShare e p
  let v : ι → ℝ := fun j => u j / x j
  let c : ι → ℝ := demand σ b e p
  let m : ι → ℝ := fun j => weightedMean η v - σ * v j - (1 - σ) * weightedMean α v
  have hp : ∀ j, 0 < p j := fun j => sq_pos_of_pos (hx j)
  have hcomponent (i : ι) :
      HasDerivAt
        (fun t : ℝ => u i * boundResidual σ b e (fun j => x j + t * u j) i)
        (u i * (u i * (e i - c i) - x i * (2 * c i * m i))) 0 := by
    have hlinear : HasDerivAt (fun t : ℝ => x i + t * u i) (u i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (x i)
    have hdemand := hasDerivAt_demand_squarePrice σ b e x u hx hI hZ i
    have h := (hlinear.mul ((hasDerivAt_const (0 : ℝ) (e i)).sub hdemand)).const_mul (u i)
    convert h using 1
    simp only [zero_mul, add_zero, squarePricePath_zero]
    dsimp only [c, p, m, η, α, v]
    ring
  have halgebra (i : ι) :
      u i * (u i * (e i - c i) - x i * (2 * c i * m i)) =
        income e p * ((η i - α i) * (v i) ^ 2 - 2 * α i * v i * m i) := by
    have hαi : α i = p i * c i / income e p :=
      expenditureShare_eq σ b e p hp hI hZ i
    rw [hαi]
    change u i * (u i * (e i - c i) - x i * (2 * c i * m i)) =
      income e p * (((x i) ^ 2 * e i / income e p - (x i) ^ 2 * c i / income e p) *
        (u i / x i) ^ 2 - 2 * ((x i) ^ 2 * c i / income e p) * (u i / x i) * m i)
    field_simp [hI, ne_of_gt (hx i)]
    ring
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun i _ => hcomponent i)
  convert hsum using 1
  unfold blockQuadraticForm
  change income e p * (∑ i, ((η i - α i) * (v i) ^ 2 - 2 * α i * v i * m i)) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (halgebra i).symm

/-- For `σ ≥ 1/2`, the derivative quadratic form of an actual fixed CES
bound block is nonnegative.  This closes the local CES-calculus part of
the finite monotonicity lemma. -/
theorem boundResidual_quadratic_nonneg [Nonempty ι]
    (σ : ℝ) (b e x u : ι → ℝ) (hσ : 1 / 2 ≤ σ)
    (hb : ∀ i, 0 < b i) (he : ∀ i, 0 ≤ e i)
    (hx : ∀ i, 0 < x i) (hI : 0 < income e (fun i => (x i) ^ 2)) :
    0 ≤ deriv
      (fun t : ℝ => ∑ i, u i * boundResidual σ b e (fun j => x j + t * u j) i) 0 := by
  have hp : ∀ i, 0 < (x i) ^ 2 := fun i => sq_pos_of_pos (hx i)
  have hZ := denominator_pos σ b (fun i => (x i) ^ 2) hb hp
  rw [(hasDerivAt_boundResidual_quadratic σ b e x u hx (ne_of_gt hI) (ne_of_gt hZ)).deriv]
  apply blockQuadraticForm_nonneg _ _ _ _ _ (le_of_lt hI) hσ
  · exact expenditureShare_sum σ b _ (ne_of_gt hZ)
  · exact incomeShare_sum e _ (ne_of_gt hI)
  · intro i
    exact le_of_lt (expenditureShare_pos σ b _ hb hp i)
  · exact incomeShare_nonneg e _ he hp hI

/-- The local bound-block conclusion for the paper's original utility
coefficients `aᵢ`, heterogeneous across nodes, and `0 < γ ≤ 2`. -/
theorem crra_boundResidual_quadratic_nonneg [Nonempty ι]
    (γ : ℝ) (a e x u : ι → ℝ) (hγ : 0 < γ) (hγ2 : γ ≤ 2)
    (ha : ∀ i, 0 < a i) (he : ∀ i, 0 ≤ e i)
    (hx : ∀ i, 0 < x i) (hI : 0 < income e (fun i => (x i) ^ 2)) :
    0 ≤ deriv
      (fun t : ℝ => ∑ i, u i * boundResidual (1 / γ)
        (fun j => (a j) ^ (1 / γ)) e (fun j => x j + t * u j) i) 0 := by
  exact boundResidual_quadratic_nonneg (1 / γ) (fun j => (a j) ^ (1 / γ)) e x u
    (inverse_gamma_ge_half hγ hγ2)
    (fun j => Real.rpow_pos_of_pos (ha j) _) he hx hI

end MarkovEquilibrium.CES
