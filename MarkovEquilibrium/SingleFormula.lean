import MarkovEquilibrium.FiniteDegree
import MarkovEquilibrium.PositiveIndex
import MarkovEquilibrium.DemandRegular

/-! The exact smooth-formula premise of Lemma 4. -/
noncomputable section
namespace MarkovEquilibrium.FinitePrimitives
open Model Filter Topology
variable {H N : Type*} [Fintype H] [Fintype N]

def SingleFormula (M : FiniteEconomy H N) (y : N → ℝ) : Prop :=
  ∃ b : DemandBranch M, ∀ᶠ x in 𝓝 y, demand M (expPrice x) = branchDemand M b (expPrice x)

theorem coordinate_smooth (M : FiniteEconomy H N) (y : N → ℝ) (h : H) (i : N)
    (b : CoordinateBranch M h i) :
    ContDiffAt ℝ 1 (fun x => coordinateDemand M h i b (expPrice x)) y := by
  have e (k : N) : ContDiffAt ℝ 1 (fun x => (expPrice x).val k) y :=
    (contDiffAt_pi.mp (show ContDiffAt ℝ 1 id y from contDiffAt_id) k).exp
  have ep (k : N) (r : ℝ) : ContDiffAt ℝ 1 (fun x => ((expPrice x).val k)^r) y :=
    (e k).rpow_const_of_ne ((expPrice y).property k).ne'
  cases b with
  | none => exact (contDiffAt_const.mul (ep i _)).mul contDiffAt_const
  | some B =>
    exact (((ContDiffAt.sum fun k _ => (e k).mul contDiffAt_const).mul
        contDiffAt_const).mul (ep i _)).div
      (ContDiffAt.sum fun k _ => contDiffAt_const.mul (ep k _))
      (block_denominator_positive M h i B (expPrice y)).ne'

theorem smooth_from_formula (M : FiniteEconomy H N) {y : N → ℝ} (hf : SingleFormula M y) :
    ContDiffAt ℝ 1 (logResidual M) y := by
  obtain ⟨b,hb⟩ := hf
  apply contDiffAt_pi.mpr
  intro n
  have h : ContDiffAt ℝ 1
      (fun x => M.resources n - ∑ i, branchDemand M b (expPrice x) i n) y :=
    contDiffAt_const.sub (ContDiffAt.sum fun i _ => coordinate_smooth M y i n (b i n))
  apply h.congr_of_eventuallyEq
  filter_upwards [hb] with x hx
  rw [logResidual,hx]

def RegularFormulas (M : FiniteEconomy H N) : Prop :=
  ∀ y, logResidual M y = 0 → SingleFormula M y ∧ jacDet (logResidual M) y ≠ 0

theorem regular_of_formulas (M : FiniteEconomy H N) (hf : RegularFormulas M) :
    RegularZeros (logResidual M) := fun y hy =>
  ⟨(smooth_from_formula M (hf y hy).1).hasStrictFDerivAt le_rfl,(hf y hy).2⟩

/-- Lemma 4 under the paper’s single-formula hypothesis, for arbitrary positive exponents. -/
theorem lemma4_regular (M : FiniteEconomy H N) (hf : RegularFormulas M) :
    ∃ s : Finset (N → ℝ), (∀ y, y ∈ s ↔ logResidual M y = 0) ∧
      (∑ y ∈ s, if 0 < jacDet (logResidual M) y then (1:ℤ) else -1) = 1 :=
  finite_regular_index_sum M (regular_of_formulas M hf)

/-- Lemma 4 in one statement. The degree conclusion has no regularity premise.
The conditional second part counts the regular clearing prices with sign. -/
theorem lemma4 (M : FiniteEconomy H N) :
    Degree.degree (logResidual M) = 1 ∧
    (RegularFormulas M → ∃ s : Finset (N → ℝ), (∀ y, y ∈ s ↔ logResidual M y = 0) ∧
      (∑ y ∈ s, if 0 < jacDet (logResidual M) y then (1 : ℤ) else -1) = 1) :=
  ⟨finite_degree_one M, lemma4_regular M⟩

/-- No degree theory or nonsingularity assumption is needed at γ ≤ 2. -/
theorem lemma4_monotone (M : FiniteEconomy H N) (hg : ∀ h, M.gamma h ≤ 2)
    (hf : ∀ y, logResidual M y = 0 → SingleFormula M y) :
    ∃ s : Finset (N → ℝ), (∀ y, y ∈ s ↔ logResidual M y = 0) ∧
      (∑ y ∈ s, if 0 < jacDet (logResidual M) y then (1:ℤ) else -1) = 1 :=
  index_sum_of_monotone M hg fun y hy => (smooth_from_formula M (hf y hy)).differentiableAt le_rfl

end MarkovEquilibrium.FinitePrimitives
