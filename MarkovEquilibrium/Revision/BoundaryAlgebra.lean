import MarkovEquilibrium.DemandLemmas

/-!
The algebra of Appendix A, Lemmas 3 and 5. The gain below is four
times the block improvement in Step 1. Using derivatives at the
active point avoids having to double K in a neighborhood.
-/

noncomputable section
open scoped BigOperators
namespace MarkovEquilibrium.Revision.Boundary
open FiniteMarket FinitePrimitives Model

variable {I : Type*} [Fintype I]

/-- A positive improvement except when q is exactly 1/2. -/
def gain (q K : ℝ) := (2*q-1)^2 / ((2*q-1)^2 + 2 + 8*q^2*K)

theorem gain_le_one {q K : ℝ} (hK : 0 ≤ K) : gain q K ≤ 1 := by
  have h : 0 ≤ 8*q^2*K := by positivity
  unfold gain
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem gain_pos {q K : ℝ} (hq : 1/2 < q) (hK : 0 ≤ K) : 0 < gain q K := by
  have h : 0 < 2*q-1 := by linarith
  unfold gain
  positivity

/-- The comparison of the two block averages follows directly from
nonnegative variance under the expenditure measure. -/
theorem mean_gap (α η v : I → ℝ) (K : ℝ)
    (hα : ∑ i, α i = 1) (ha : ∀ i, 0 ≤ α i)
    (hK : ∀ i, α i ≤ K * η i) :
    (weightedMean α v - weightedMean η v)^2 ≤ K * weightedVariance η v := by
  let A := weightedMean α v
  let B := weightedMean η v
  have hmean : (∑ i, α i * (v i - B)^2) =
      weightedVariance α v + (A - B)^2 := by
    calc
      _ = ∑ i, (α i * (v i)^2 - (2 * B) * (α i * v i) + B^2 * α i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = secondMoment α v - (2 * B) * A + B^2 * (∑ i, α i) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, secondMoment, A, weightedMean]
      _ = _ := by
        rw [weightedVariance_eq α v hα,hα]
        dsimp [A]
        ring
  calc
    _ ≤ ∑ i, α i * (v i - B)^2 := by
      rw [hmean]
      exact le_add_of_nonneg_left (weightedVariance_nonneg _ _ ha)
    _ ≤ _ := by
      unfold weightedVariance
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hK i) (sq_nonneg _)

theorem gain_estimate {A B V q K : ℝ}
    (hv : 0 ≤ V) (hk : 0 ≤ K) (h : (A-B)^2 ≤ K * V) :
    gain q K * (V+B^2) ≤ (2*q*A-B)^2 + V := by
  let D := (2*q-1)^2 + 2 + 8*q^2*K
  have hd : 0 < D := by unfold D; positivity
  have h1 : (2*q-1)^2 * B^2 ≤ 2*(2*q*A-B)^2 + 8*q^2*(A-B)^2 := by
    linarith only [sq_nonneg ((2*q*A-B) + 2*q*(A-B))]
  have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ 8*q^2 by positivity)
  have h3 := mul_nonneg (show 0 ≤ (2*q-1)^2 + 8*q^2*K by positivity)
    (sq_nonneg (2*q*A-B))
  unfold gain
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).mpr
  unfold D
  linarith only [h1,h2,h3, hv]

/-- A single inequality used with ε = 0 for Lemma 3 and with
ε = gain q K for Lemma 5. -/
theorem block_bound (α η v : I → ℝ) (q σ ε K : ℝ)
    (hq : 0 ≤ q) (hσ : 1-q ≤ σ)
    (hα : ∑ i, α i = 1) (hη : ∑ i, η i = 1)
    (ha : ∀ i, 0 ≤ α i) (he : ∀ i, 0 ≤ η i)
    (hk : 0 ≤ K) (hcase : ε = 0 ∨ ε = gain q K ∧ ∀ i, α i ≤ K * η i) :
    (∑ i, q * α i * v i * ((1-q)*v i + (weightedMean η v - σ*v i -
      (1-σ)*weightedMean α v))) ≤
    (1-ε)/4 * secondMoment η v := by
  let A := weightedMean α v
  let B := weightedMean η v
  have hid :
      (∑ i, q * α i * v i * ((1-q)*v i + (B - σ*v i - (1-σ)*A))) =
      -(q*(σ-(1-q))) * weightedVariance α v - (q*A)^2 + q*A*B := by
    calc
      _ = ∑ i, (q * (1-q-σ) * (α i * (v i)^2) +
          (q * (B-(1-σ)*A)) * (α i * v i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = q * (1-q-σ) * secondMoment α v + (q * (B-(1-σ)*A)) * A := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, secondMoment, A, weightedMean]
      _ = _ := by
        rw [weightedVariance_eq α v hα]
        dsimp [A]
        ring
  have hgain : ε * (weightedVariance η v+B^2) ≤ (2*q*A-B)^2 + weightedVariance η v := by
    rcases hcase with rfl | ⟨rfl,hc⟩
    · rw [zero_mul]
      exact add_nonneg (sq_nonneg _) (weightedVariance_nonneg _ _ he)
    · exact gain_estimate (weightedVariance_nonneg _ _ he) hk (mean_gap α η v K hα ha hc)
  have hvar := mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hσ)) (weightedVariance_nonneg α v ha)
  have hηv : secondMoment η v = weightedVariance η v+B^2 := by
    rw [weightedVariance_eq η v hη]
    exact sub_add_cancel _ _ |>.symm
  change (∑ i, q * α i * v i * ((1-q)*v i + (B - σ*v i - (1-σ)*A))) ≤ _
  rw [hid,hηv]
  linarith only [hvar,hgain]

end MarkovEquilibrium.Revision.Boundary
