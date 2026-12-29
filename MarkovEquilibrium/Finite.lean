import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!+# Finite-market algebra and uniqueness

This file formalizes the algebraic core of Lemma 3 in the accompanying note.
The actual CES differentiation formula is supplied in `CES.lean`.  Existence of
a finite active-set partition and finite equilibrium existence are not proved
here.  Integration across a specified finite partition is proved, including
nondifferentiable cut points.
Clearing-price uniqueness follows either from the global energy inequality or
from the explicit finite-segment certificates used to establish that inequality.

All declarations below are proofs; there are no additional axioms or `sorry`s.
-/

namespace MarkovEquilibrium.FiniteMarket

open Finset Set

variable {ι : Type*} [Fintype ι]

/-- The nonnegative-consumption and subtree-floor feasible set.  No special
property of the subtree family is needed for its convexity. -/
def auxiliaryFeasible (subtree : ι → Finset ι) (p e : ι → ℝ) : Set (ι → ℝ) :=
  {c | (∀ i, 0 ≤ c i) ∧ ∀ v, 0 ≤ ∑ i ∈ subtree v, p i * (c i - e i)}

omit [Fintype ι] in
theorem auxiliaryFeasible_convex (subtree : ι → Finset ι) (p e : ι → ℝ) :
    Convex ℝ (auxiliaryFeasible subtree p e) := by
  intro c hc d hd a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hc.1 i)) (mul_nonneg hb (hd.1 i))
  · intro v
    have hsum :
        (∑ i ∈ subtree v, p i * ((a • c + b • d) i - e i)) =
          a * (∑ i ∈ subtree v, p i * (c i - e i)) +
          b * (∑ i ∈ subtree v, p i * (d i - e i)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [congrArg (fun t : ℝ => t * (p i * e i)) hab]
    rw [hsum]
    exact add_nonneg (mul_nonneg ha (hc.2 v)) (mul_nonneg hb (hd.2 v))

omit [Fintype ι] in
/-- The compact-capture step of the finite auxiliary demand argument.

Strict concavity and a compact set capturing every possible maximizer are
explicit hypotheses.  Establishing those facts for the CRRA objective is a
separate analytic obligation, not a hidden assumption in the theorem name.
-/
theorem demand_exists_unique_of_compact_capture
    (objective : (ι → ℝ) → ℝ) (D K : Set (ι → ℝ))
    (hstrict : StrictConcaveOn ℝ D objective)
    (hcompact : IsCompact K) (hsub : K ⊆ D)
    (hcontinuous : ContinuousOn objective K)
    (anchor : ι → ℝ) (hanchor : anchor ∈ K)
    (hcapture : ∀ x ∈ D, x ∉ K → objective x ≤ objective anchor) :
    ∃! c, c ∈ D ∧ IsMaxOn objective D c := by
  obtain ⟨c, hcK, hmaxK⟩ := hcompact.exists_isMaxOn ⟨anchor, hanchor⟩ hcontinuous
  have hmaxD : IsMaxOn objective D c := by
    intro x hx
    by_cases hxK : x ∈ K
    · exact hmaxK hxK
    · exact (hcapture x hx hxK).trans (hmaxK hanchor)
  refine ⟨c, ⟨hsub hcK, hmaxD⟩, ?_⟩
  intro d hd
  exact hstrict.eq_of_isMaxOn hd.2 hmaxD hd.1 (hsub hcK)

noncomputable def weightedMean (w v : ι → ℝ) : ℝ :=
  ∑ i, w i * v i

noncomputable def secondMoment (w v : ι → ℝ) : ℝ :=
  ∑ i, w i * (v i) ^ 2

noncomputable def weightedVariance (w v : ι → ℝ) : ℝ :=
  ∑ i, w i * (v i - weightedMean w v) ^ 2

theorem weightedVariance_nonneg (w v : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ weightedVariance w v := by
  unfold weightedVariance
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem weightedVariance_eq (w v : ι → ℝ)
    (hw : ∑ i, w i = 1) :
    weightedVariance w v = secondMoment w v - (weightedMean w v) ^ 2 := by
  calc
    weightedVariance w v =
        ∑ i, (w i * (v i) ^ 2 -
          (2 * weightedMean w v) * (w i * v i) +
          (weightedMean w v) ^ 2 * w i) := by
      unfold weightedVariance
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = secondMoment w v -
        (2 * weightedMean w v) * weightedMean w v +
        (weightedMean w v) ^ 2 * (∑ i, w i) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, secondMoment, weightedMean]
    _ = secondMoment w v - (weightedMean w v) ^ 2 := by
      rw [hw]
      ring

/-- The directional quadratic form obtained from the CES block derivative.
The derivation of this expression by differentiation is proved in `CES.lean`.
Here `αᵢ = pᵢcᵢ/I`, `ηᵢ = pᵢeᵢ/I`, and `vᵢ = uᵢ/√pᵢ`.
-/
noncomputable def blockQuadraticForm
    (I σ : ℝ) (α η v : ι → ℝ) : ℝ :=
  I * ∑ i, ((η i - α i) * (v i) ^ 2 -
    2 * α i * v i *
      (weightedMean η v - σ * v i - (1 - σ) * weightedMean α v))

/-- The exact variance identity (equation (7) of the note). -/
theorem blockQuadraticForm_eq (I σ : ℝ) (α η v : ι → ℝ)
    (hα : ∑ i, α i = 1) (hη : ∑ i, η i = 1) :
    blockQuadraticForm I σ α η v =
      I * ((2 * σ - 1) * weightedVariance α v +
        weightedVariance η v +
        (weightedMean α v - weightedMean η v) ^ 2) := by
  calc
    blockQuadraticForm I σ α η v =
        I * ∑ i, (η i * (v i) ^ 2 +
          (2 * σ - 1) * (α i * (v i) ^ 2) +
          (2 * (1 - σ) * weightedMean α v - 2 * weightedMean η v) *
            (α i * v i)) := by
      unfold blockQuadraticForm
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = I * (secondMoment η v + (2 * σ - 1) * secondMoment α v +
        (2 * (1 - σ) * weightedMean α v - 2 * weightedMean η v) *
          weightedMean α v) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
        secondMoment, weightedMean]
    _ = _ := by
      rw [weightedVariance_eq α v hα, weightedVariance_eq η v hη]
      ring

theorem inverse_gamma_ge_half {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ ≤ 2) :
    (1 / 2 : ℝ) ≤ 1 / γ := by
  apply (le_div_iff₀ hγ).2
  nlinarith

theorem freeBlock_coefficient_nonneg {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ ≤ 2) : 0 ≤ 2 / γ - 1 := by
  have h : (1 : ℝ) ≤ 2 / γ := (le_div_iff₀ hγ).2 (by simpa using hγ2)
  linarith

theorem blockQuadraticForm_nonneg (I σ : ℝ) (α η v : ι → ℝ)
    (hI : 0 ≤ I) (hσ : 1 / 2 ≤ σ)
    (hα : ∑ i, α i = 1) (hη : ∑ i, η i = 1)
    (hαnonneg : ∀ i, 0 ≤ α i) (hηnonneg : ∀ i, 0 ≤ η i) :
    0 ≤ blockQuadraticForm I σ α η v := by
  rw [blockQuadraticForm_eq I σ α η v hα hη]
  apply mul_nonneg hI
  apply add_nonneg
  · exact add_nonneg
      (mul_nonneg (by linarith) (weightedVariance_nonneg α v hαnonneg))
      (weightedVariance_nonneg η v hηnonneg)
  · exact sq_nonneg _

theorem crra_blockQuadraticForm_nonneg (I γ : ℝ) (α η v : ι → ℝ)
    (hI : 0 ≤ I) (hγ : 0 < γ) (hγ2 : γ ≤ 2)
    (hα : ∑ i, α i = 1) (hη : ∑ i, η i = 1)
    (hαnonneg : ∀ i, 0 ≤ α i) (hηnonneg : ∀ i, 0 ≤ η i) :
    0 ≤ blockQuadraticForm I (1 / γ) α η v :=
  blockQuadraticForm_nonneg I (1 / γ) α η v hI
    (inverse_gamma_ge_half hγ hγ2) hα hη hαnonneg hηnonneg

/-- A pointwise form of the global energy inequality in equation (6).
Its validity for an actual CES auxiliary market is an explicit input here. -/
def WeightedStrongMonotoneOn (F : (ι → ℝ) → (ι → ℝ))
    (d : ι → ℝ) (D : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D,
    (∑ i, d i * (x i - y i) ^ 2) ≤
      ∑ i, (x i - y i) * (F x i - F y i)

omit [Fintype ι] in
/-- Integrate a lower derivative bound over finitely many closed intervals.
The function need not be differentiable at the partition points. -/
theorem piecewise_derivative_lower_bound
    (g : ℝ → ℝ) (κ : ℝ) (N : ℕ) (t : ℕ → ℝ)
    (hordered : ∀ k, k < N → t k ≤ t (k + 1))
    (hcont : ∀ k, k < N → ContinuousOn g (Icc (t k) (t (k + 1))))
    (hdiff : ∀ k, k < N → DifferentiableOn ℝ g (Ioo (t k) (t (k + 1))))
    (hderiv : ∀ k, k < N → ∀ z ∈ Ioo (t k) (t (k + 1)), κ ≤ deriv g z) :
    κ * (t N - t 0) ≤ g (t N) - g (t 0) := by
  have hstep (k : ℕ) (hk : k < N) :
      κ * (t (k + 1) - t k) ≤ g (t (k + 1)) - g (t k) := by
    exact (convex_Icc (t k) (t (k + 1))).mul_sub_le_image_sub_of_le_deriv (hcont k hk)
        (by simpa only [interior_Icc] using hdiff k hk)
        (by simpa only [interior_Icc] using hderiv k hk)
        (t k) ⟨le_rfl, hordered k hk⟩
        (t (k + 1)) ⟨hordered k hk, le_rfl⟩ (hordered k hk)
  have hpartial : ∀ j, j ≤ N → κ * (t j - t 0) ≤ g (t j) - g (t 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      have hprev := ih ((Nat.le_succ j).trans hj)
      have hnext := hstep j (Nat.lt_of_succ_le hj)
      nlinarith
  exact hpartial N le_rfl

noncomputable def segmentScalar (F : (ι → ℝ) → (ι → ℝ))
    (x y : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (x i - y i) * F (fun j => y j + t * (x j - y j)) i

theorem segmentScalar_one_sub_zero (F : (ι → ℝ) → (ι → ℝ)) (x y : ι → ℝ) :
    segmentScalar F x y 1 - segmentScalar F x y 0 =
      ∑ i, (x i - y i) * (F x i - F y i) := by
  have h1 : (fun j => y j + (1 : ℝ) * (x j - y j)) = x := by
    funext j
    ring
  have h0 : (fun j => y j + (0 : ℝ) * (x j - y j)) = y := by
    funext j
    ring
  unfold segmentScalar
  rw [h1, h0]
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- Explicit analytic information needed on a price segment.

This structure does not assume the global energy inequality.  It requires a
finite partition, continuity on each closed piece, differentiability on each
open piece, and the local directional-derivative lower bound.  Producing this
certificate from an actual auxiliary demand function is an outstanding task.
-/
structure SegmentDerivativeCertificate (F : (ι → ℝ) → (ι → ℝ))
    (d x y : ι → ℝ) where
  pieces : ℕ
  endpoint : ℕ → ℝ
  first : endpoint 0 = 0
  last : endpoint pieces = 1
  ordered : ∀ k, k < pieces → endpoint k ≤ endpoint (k + 1)
  continuousPiece : ∀ k, k < pieces →
    ContinuousOn (segmentScalar F x y) (Icc (endpoint k) (endpoint (k + 1)))
  differentiablePiece : ∀ k, k < pieces →
    DifferentiableOn ℝ (segmentScalar F x y) (Ioo (endpoint k) (endpoint (k + 1)))
  derivativeBound : ∀ k, k < pieces → ∀ z ∈ Ioo (endpoint k) (endpoint (k + 1)),
    (∑ i, d i * (x i - y i) ^ 2) ≤ deriv (segmentScalar F x y) z

/-- The integration step of Lemma 3, allowing nondifferentiable cut points. -/
theorem energy_of_segmentCertificates (F : (ι → ℝ) → (ι → ℝ))
    (d : ι → ℝ) (D : Set (ι → ℝ))
    (hcert : ∀ x ∈ D, ∀ y ∈ D, Nonempty (SegmentDerivativeCertificate F d x y)) :
    WeightedStrongMonotoneOn F d D := by
  intro x hx y hy
  obtain ⟨cert⟩ := hcert x hx y hy
  have h := piecewise_derivative_lower_bound
    (segmentScalar F x y) (∑ i, d i * (x i - y i) ^ 2)
    cert.pieces cert.endpoint cert.ordered cert.continuousPiece
    cert.differentiablePiece cert.derivativeBound
  simpa only [cert.first, cert.last, sub_zero, mul_one,
    segmentScalar_one_sub_zero] using h

theorem weightedStrongMonotone_zero_unique
    (F : (ι → ℝ) → (ι → ℝ)) (d : ι → ℝ) (D : Set (ι → ℝ))
    (hd : ∀ i, 0 < d i) (hF : WeightedStrongMonotoneOn F d D)
    {x y : ι → ℝ} (hx : x ∈ D) (hy : y ∈ D)
    (hFx : F x = 0) (hFy : F y = 0) : x = y := by
  classical
  have hbound : (∑ i, d i * (x i - y i) ^ 2) ≤ 0 := by
    simpa [hFx, hFy] using hF x hx y hy
  have hn : ∀ i, 0 ≤ d i * (x i - y i) ^ 2 :=
    fun i => mul_nonneg (le_of_lt (hd i)) (sq_nonneg _)
  funext i
  have hi : d i * (x i - y i) ^ 2 ≤
      ∑ j, d j * (x j - y j) ^ 2 :=
    Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  have hm : d i * (x i - y i) ^ 2 = 0 :=
    le_antisymm (hi.trans hbound) (hn i)
  have hs : (x i - y i) ^ 2 = 0 :=
    (mul_eq_zero.mp hm).resolve_left (ne_of_gt (hd i))
  have hz : x i - y i = 0 := (sq_eq_zero_iff).mp hs
  exact sub_eq_zero.mp hz

def positiveOrthant : Set (ι → ℝ) := {x | ∀ i, 0 < x i}

/-- The transformed excess supply used in the finite-tree lemmas. -/
noncomputable def squaredPriceResidual (E : ι → ℝ)
    (C : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ι → ℝ :=
  fun i => x i * (E i - C (fun j => (x j) ^ 2) i)

omit [Fintype ι] in
theorem squaredPriceResidual_sqrt_zero (E p : ι → ℝ)
    (C : (ι → ℝ) → (ι → ℝ))
    (hp : ∀ i, 0 ≤ p i) (hclear : C p = E) :
    squaredPriceResidual E C (fun i => Real.sqrt (p i)) = 0 := by
  have hs : (fun i => (Real.sqrt (p i)) ^ 2) = p := by
    funext i
    exact Real.sq_sqrt (hp i)
  funext i
  simp only [squaredPriceResidual, hs, hclear, sub_self, mul_zero, Pi.zero_apply]

/-- The clearing-price uniqueness implication in Lemma 3.
The global energy inequality is kept visible as a hypothesis. -/
theorem clearing_price_unique_of_energy (E d : ι → ℝ)
    (C : (ι → ℝ) → (ι → ℝ))
    (hd : ∀ i, 0 < d i)
    (henergy : WeightedStrongMonotoneOn
      (squaredPriceResidual E C) d positiveOrthant)
    {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hCp : C p = E) (hCq : C q = E) : p = q := by
  have hs : (fun i => Real.sqrt (p i)) = (fun i => Real.sqrt (q i)) :=
    weightedStrongMonotone_zero_unique
      (squaredPriceResidual E C) d positiveOrthant hd henergy
      (fun i => Real.sqrt_pos.2 (hp i))
      (fun i => Real.sqrt_pos.2 (hq i))
      (squaredPriceResidual_sqrt_zero E p C (fun i => le_of_lt (hp i)) hCp)
      (squaredPriceResidual_sqrt_zero E q C (fun i => le_of_lt (hq i)) hCq)
  funext i
  calc
    p i = (Real.sqrt (p i)) ^ 2 := (Real.sq_sqrt (le_of_lt (hp i))).symm
    _ = (Real.sqrt (q i)) ^ 2 := congrArg (fun r : ℝ => r ^ 2) (congrFun hs i)
    _ = q i := Real.sq_sqrt (le_of_lt (hq i))

theorem exists_unique_clearing_of_exists_and_energy (E d : ι → ℝ)
    (C : (ι → ℝ) → (ι → ℝ))
    (hd : ∀ i, 0 < d i)
    (henergy : WeightedStrongMonotoneOn
      (squaredPriceResidual E C) d positiveOrthant)
    (hex : ∃ p, (∀ i, 0 < p i) ∧ C p = E) :
    ∃! p, (∀ i, 0 < p i) ∧ C p = E := by
  obtain ⟨p, hp, hCp⟩ := hex
  refine ⟨p, ⟨hp, hCp⟩, ?_⟩
  intro q hq
  exact clearing_price_unique_of_energy E d C hd henergy hq.1 hp hq.2 hCp

theorem clearing_price_unique_of_segmentCertificates (E d : ι → ℝ)
    (C : (ι → ℝ) → (ι → ℝ)) (hd : ∀ i, 0 < d i)
    (hcert : ∀ x ∈ (positiveOrthant : Set (ι → ℝ)),
      ∀ y ∈ (positiveOrthant : Set (ι → ℝ)),
      Nonempty (SegmentDerivativeCertificate (squaredPriceResidual E C) d x y))
    {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hCp : C p = E) (hCq : C q = E) : p = q :=
  clearing_price_unique_of_energy E d C hd
    (energy_of_segmentCertificates (squaredPriceResidual E C) d positiveOrthant hcert)
    hp hq hCp hCq

end MarkovEquilibrium.FiniteMarket
