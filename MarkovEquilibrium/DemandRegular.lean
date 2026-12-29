import MarkovEquilibrium.DemandDegree

/-! # Lemma 4. Finiteness of regular clearing prices without degree theory -/

noncomputable section
namespace MarkovEquilibrium.FinitePrimitives
open Model Filter Topology

variable {H N : Type*} [Fintype H] [Fintype N]

theorem isolate_regular_zero {F : (N → ℝ) → N → ℝ} {y : N → ℝ}
    (hy : F y = 0) (hd : HasStrictFDerivAt F (fderiv ℝ F y) y)
    (hn : jacDet F y ≠ 0) :
    ∀ᶠ z in 𝓝 y, F z = 0 → z = y := by
  let e := (LinearMap.equivOfDetNeZero (fderiv ℝ F y).toLinearMap hn).toContinuousLinearEquiv
  have he : HasStrictFDerivAt F (e : (N → ℝ) →L[ℝ] (N → ℝ)) y := hd
  filter_upwards [he.eventually_left_inverse] with z hz
  intro h
  rw [h,← hy] at hz
  exact hz.symm.trans he.localInverse_apply_image

theorem regular_zeros_finite {F : (N → ℝ) → N → ℝ}
    (hk : IsCompact {y | F y = 0}) (hr : RegularZeros F) :
    Set.Finite {y | F y = 0} := by
  let U := fun y => {z | F z = 0 → z = y}
  have hU (y : N → ℝ) (hy : F y = 0) : U y ∈ 𝓝 y :=
    isolate_regular_zero hy (hr y hy).1 (hr y hy).2
  obtain ⟨s,_,hs⟩ := hk.elim_nhds_subcover U hU
  apply s.finite_toSet.subset
  intro z hz
  obtain ⟨y,hy,he⟩ := Set.mem_iUnion₂.mp (hs hz)
  rw [show z = y from he hz]
  exact hy

/-- No degree rules are needed for finiteness, even when risk aversion
exceeds two. -/
theorem finite_regular_zeros (M : FiniteEconomy H N)
    (hr : RegularZeros (logResidual M)) :
    Set.Finite {y | logResidual M y = 0} :=
  regular_zeros_finite (logResidual_compact_zeros M) hr

theorem finite_regular_prices (M : FiniteEconomy H N)
    (hr : RegularZeros (logResidual M)) :
    Set.Finite {p | ∃ c, IsFiniteClearing M p c} := by
  apply ((finite_regular_zeros M hr).image (fun y => (expPrice y).val)).subset
  rintro p ⟨c,hc⟩
  let y := fun n => Real.log (p n)
  have he : (expPrice y).val = p := funext fun n => Real.exp_log (hc.1 n)
  refine ⟨y,(logResidual_zero_iff M y).mpr ?_,he⟩
  rw [he]
  exact ⟨c,hc⟩

end MarkovEquilibrium.FinitePrimitives
