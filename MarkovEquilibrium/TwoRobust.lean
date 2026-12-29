import MarkovEquilibrium.TwoTheorem

/-! Remark 2(iv). A global bound on the threshold in (33) exhibits a single
open set of primitives containing every economy with state-independent τ,
even when both exponents vary. -/

noncomputable section
namespace MarkovEquilibrium
open Set Real TwoCriterion
variable {S J : Type*} [Fintype S]

namespace TwoCriterion

/-- The sufficient spread threshold in (33) is always at least exp(4). -/
theorem universal_spread {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b < 1) :
    exp 4 ≤ threshold a b := by
  have A : 0 < 1-a := by linarith
  have B : 0 < 1-b := by linarith
  have T : 0 < 1-a-b := by linarith
  have C := div_pos B A
  have aux := Real.log_le_log T
    (show 1-a-b ≤ (1-a)*(1-b) by nlinarith [mul_pos ha hb])
  rw [log_mul A.ne' B.ne'] at aux
  apply (Real.le_log_iff_exp_le (threshold_pos ha hb hab)).mp
  rw [log_threshold ha hb hab, log_div C.ne' T.ne', log_inv, log_mul C.ne' T.ne',
    log_div B.ne' A.ne']
  rw [show (4:ℝ) = 2+2 by norm_num]
  apply add_le_add
  · apply (le_div_iff₀ ha).mpr
    linarith [log_le_sub_one_of_pos A]
  · apply (le_div_iff₀ hb).mpr
    linarith [log_le_sub_one_of_pos B]

end TwoCriterion

namespace TwoPath
open Model

/-- An explicit strict neighborhood independent of the values of the
exponents, stated as a bound on the resource-adjusted relative tastes. -/
def SmallSpread (M : Economy Bool S) : Prop :=
  ∀ s t, (econ M).τ s / (econ M).τ t < exp 4

theorem test_of_spread (M : Economy Bool S)
    (h : ∀ s t, (econ M).τ s / (econ M).τ t ≤ exp 4) : Test M := by
  have ha := one_div_pos.mpr (M.gamma_pos false)
  have hb := one_div_pos.mpr (M.gamma_pos true)
  rcases lt_or_ge (1/M.gamma false + 1/M.gamma true) 1 with hl | hl
  · exact (test_iff_spread M hl).mpr fun s t => (h s t).trans (universal_spread ha hb hl)
  · exact eligible_of_sum ha hb (econ M).static_eq hl

theorem small_of_constant (M : Economy Bool S)
    (h : ∀ s t, (econ M).τ s = (econ M).τ t) : SmallSpread M := by
  intro s t
  rw [h s t,div_self ((econ M).τ_pos t).ne']
  exact Real.one_lt_exp_iff.mpr (by norm_num)

variable {X : Type*} [TopologicalSpace X] (D : X → Economy Bool S)

/-- Continuity of the primitive components that enter the adjusted ratio.
The transition matrix and discount factor do not enter the test. -/
structure ContinuousData : Prop where
  gamma : ∀ h, Continuous (fun x => (D x).gamma h)
  taste : ∀ h s, Continuous (fun x => (D x).taste h s)
  floor : ∀ h s, Continuous (fun x => (D x).floor h s)
  pledgeable : ∀ h s, Continuous (fun x => (D x).pledgeable h s)

theorem continuous_tau (h : ContinuousData D) (s : S) :
    Continuous (fun x => (econ (D x)).τ s) := by
  have hc : Continuous (fun x => (D x).resources s) :=
    continuous_finset_sum _ fun i _ => (h.floor i s).add (h.pledgeable i s)
  exact ((h.taste true s).div (h.taste false s) (fun x => ((D x).taste_pos false s).ne')).mul
    (hc.rpow ((h.gamma false).sub (h.gamma true)) (fun x => Or.inl ((econ (D x)).hE s).ne'))

theorem small_open (h : ContinuousData D) : IsOpen {x | SmallSpread (D x)} := by
  have e : {x | SmallSpread (D x)} =
      ⋂ s, ⋂ t, {x | (econ (D x)).τ s / (econ (D x)).τ t < exp 4} := by
    ext x
    simp [SmallSpread]
  rw [e]
  exact isOpen_iInter_of_finite fun s => isOpen_iInter_of_finite fun t =>
    isOpen_lt ((continuous_tau D h s).div (continuous_tau D h t)
      (fun x => ((econ (D x)).τ_pos t).ne')) continuous_const

/-- Every continuous family of primitives has an open neighborhood of
each constant-τ parameter on which a continuous Markov equilibrium exists
for every initial shock. -/
theorem robustness [TopologicalSpace S] [DiscreteTopology S] [Countable J]
    (h : ContinuousData D) (x₀ : X)
    (he : ∀ s t, (econ (D x₀)).τ s = (econ (D x₀)).τ t) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ∀ x ∈ U, ∀ T : EventTree (D x) J, MarkovExists (D x) T :=
  ⟨_,small_open D h,small_of_constant _ he,
    fun _ hx T => theorem2 _ T (test_of_spread _ fun s t => (hx s t).le)⟩

/-- The two numerical thresholds in Section 5.3 are exact real equalities. -/
theorem threshold_three : ((3:ℝ)/(3-2)) ^ ((2:ℝ)*3) = 729 := by
  rw [show (2:ℝ)*3 = ((6 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  norm_num

theorem threshold_two_four : threshold (1/2) (1/4) = 16384/9 := by
  rw [threshold,show 1/(1/2:ℝ)-1/(1/4:ℝ) = -((2:ℕ):ℝ) by norm_num,
    show -(1/(1/2:ℝ)+1/(1/4:ℝ)) = -((6:ℕ):ℝ) by norm_num,
    Real.rpow_neg (by norm_num),Real.rpow_neg (by norm_num),
    Real.rpow_natCast,Real.rpow_natCast]
  norm_num

/-- Common exponents allow arbitrary aggregate resources and arbitrary
state-independent tastes, including household-specific constants. -/
theorem common_tastes [TopologicalSpace S] [DiscreteTopology S] [Countable J]
    (M : Economy Bool S) (T : EventTree M J) (he : M.gamma false = M.gamma true)
    (ht : ∀ h s t, M.taste h s = M.taste h t) : MarkovExists M T := by
  apply corollary1_ii
  intro s t
  simp only [TwoSharing.Economy.τ,econ,he,sub_self,Real.rpow_zero,mul_one]
  rw [ht true s t,ht false s t]

end TwoPath
end MarkovEquilibrium
