import MarkovEquilibrium.DegreeConstruction
import MarkovEquilibrium.DemandDegree
import MarkovEquilibrium.Statements

/-!
# Lemma 4 for unrestricted positive risk aversion

Apply the constructed degree to the log-price excess-supply map. No degree
argument is required from the caller. The final theorem also proves the
original matrix formulation for every selection of household demand.
-/

noncomputable section
namespace MarkovEquilibrium.FinitePrimitives
open Model
open scoped Classical
variable {H N : Type*} [Fintype H] [Fintype N]

/-- The log-price excess supply has degree one, even with singular zeros. -/
theorem finite_degree_one (M : FiniteEconomy H N) :
    Degree.degree (logResidual M) = 1 :=
  (Degree.invariance (finite_degree_homotopy M)).trans (Degree.normalization N)

/-- Ordinary differentiability and nonsingularity at each zero suffice. -/
theorem finite_simple_index_sum (M : FiniteEconomy H N)
    (hr : Degree.SimpleZeros (logResidual M)) :
    ∃ s : Finset (N → ℝ), (∀ y, y ∈ s ↔ logResidual M y = 0) ∧
      (∑ y ∈ s, if 0 < jacDet (logResidual M) y then (1:ℤ) else -1) = 1 := by
  obtain ⟨s, hs, hd⟩ := Degree.signed_index_sum (logResidual_continuous M)
    (logResidual_compact_zeros M) hr
  exact ⟨s, hs, hd.trans (finite_degree_one M)⟩

/-- Regular-value formula for the earlier strict derivative convention. -/
theorem finite_regular_index_sum (M : FiniteEconomy H N)
    (hr : RegularZeros (logResidual M)) :
    ∃ s : Finset (N → ℝ), (∀ y, y ∈ s ↔ logResidual M y = 0) ∧
      (∑ y ∈ s, if 0 < jacDet (logResidual M) y then (1:ℤ) else -1) = 1 :=
  finite_simple_index_sum M (Degree.simple_of_regular hr)

/-- The determinant at a unique simple clearing price is positive. -/
theorem finite_unique_det_pos (M : FiniteEconomy H N)
    (y : N → ℝ) (hy : logResidual M y = 0) (hu : ∀ z, logResidual M z = 0 → z = y)
    (hr : DifferentiableAt ℝ (logResidual M) y)
    (hn : jacDet (logResidual M) y ≠ 0) :
    0 < jacDet (logResidual M) y := by
  obtain ⟨s, hs, hd⟩ := finite_simple_index_sum M (fun z hz => by
    rw [hu z hz]
    exact ⟨hr, hn⟩)
  have hsingle : s = {y} := by
    ext z
    rw [Finset.mem_singleton, hs z]
    exact ⟨hu z, fun he => he.symm ▸ hy⟩
  by_contra h
  simp [hsingle, h] at hd

/-- No regularity of any other clearing price is needed. -/
theorem finite_negative_index_another (M : FiniteEconomy H N)
    (y : N → ℝ) (hy : logResidual M y = 0)
    (hr : DifferentiableAt ℝ (logResidual M) y)
    (hn : jacDet (logResidual M) y < 0) :
    ∃ z, z ≠ y ∧ logResidual M z = 0 := by
  by_contra h
  have hu : ∀ z, logResidual M z = 0 → z = y := fun z hz => by
    by_contra hne
    exact h ⟨z, hne, hz⟩
  exact lt_asymm hn (finite_unique_det_pos M y hy hu hr hn.ne)

/-- A second zero gives an actual different positive clearing price vector. -/
theorem finite_negative_index_another_price (M : FiniteEconomy H N)
    (y : N → ℝ) (hy : logResidual M y = 0)
    (hr : DifferentiableAt ℝ (logResidual M) y)
    (hn : jacDet (logResidual M) y < 0) :
    ∃ p c, p ≠ (expPrice y).val ∧ IsFiniteClearing M p c := by
  obtain ⟨z, hz, hzero⟩ := finite_negative_index_another M y hy hr hn
  obtain ⟨c, hc⟩ := (logResidual_zero_iff M z).mp hzero
  refine ⟨_, c, fun he => hz (funext fun i => Real.exp_injective ?_), hc⟩
  exact congrFun he i

theorem selected_logResidual_eq (M : FiniteEconomy H N)
    {D : (N → ℝ) → H → N → ℝ} (hd : Statements.DemandSelection M D) :
    Statements.logResidual M D = logResidual M := by
  funext y
  have he : D (expPrice y).val = demand M (expPrice y) := funext fun h =>
    (((finite_demand_from_primitives M).2 (expPrice y)).2.2.1 h _).mp
      (hd (expPrice y).val (expPrice y).property h)
  change (fun n => M.resources n - ∑ h, D (expPrice y).val h n) = _
  rw [he]
  rfl

theorem selected_logJacobian_det (M : FiniteEconomy H N)
    {D : (N → ℝ) → H → N → ℝ} (hd : Statements.DemandSelection M D) (y : N → ℝ) :
    Matrix.det (Statements.logJacobian M D y) = jacDet (logResidual M) y := by
  classical
  have hmat : Statements.logJacobian M D y =
      LinearMap.toMatrix' (fderiv ℝ (Statements.logResidual M D) y).toLinearMap := rfl
  rw [hmat,LinearMap.det_toMatrix',selected_logResidual_eq M hd]
  rfl

/-- The matrix-based index claim originally stated in `Statements`. -/
theorem finite_index_claim (M : FiniteEconomy H N) : Statements.FiniteIndexClaim M := by
  intro D hd y hy hdiff hneg
  rw [selected_logResidual_eq M hd] at hy hdiff ⊢
  rw [selected_logJacobian_det M hd] at hneg
  exact finite_negative_index_another M y hy hdiff hneg

end MarkovEquilibrium.FinitePrimitives
