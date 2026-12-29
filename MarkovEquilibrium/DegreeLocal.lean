import Mathlib

/-!
# Regular values and the integral at the zeros of a smooth map

The target and source have the same dimension. On each disjoint inverse chart
the signed Jacobian differs from the change-of-variables factor by a constant
sign. Compactness excludes contributions away from these charts.
-/

noncomputable section

namespace MarkovEquilibrium.Degree

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff

variable {N : Type*} [Fintype N]

/-- Sard's theorem in equal dimensions gives regular values arbitrarily close to zero. -/
theorem regular_value (G : (N → ℝ) → (N → ℝ)) (hg : ContDiff ℝ ∞ G)
    {ε : ℝ} (he : 0 < ε) :
    ∃ y, ‖y‖ < ε ∧ ∀ x, G x = y → (fderiv ℝ G x).det ≠ 0 := by
  let K := {x : N → ℝ | (fderiv ℝ G x).det = 0}
  have hK : volume (G '' K) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (s := K) (f := G) (f' := fderiv ℝ G)
      (fun x _ => ((hg.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt)
      (fun _ hx => hx)
  have hpos : 0 < volume (ball (0 : N → ℝ) ε) :=
    isOpen_ball.measure_pos volume ⟨0, mem_ball_self he⟩
  have h : ¬ball (0 : N → ℝ) ε ⊆ G '' K := fun hsub =>
    not_le_of_gt hpos ((measure_mono hsub).trans_eq hK)
  obtain ⟨y, hy, hy'⟩ := not_subset.mp h
  exact ⟨y, by simpa using hy, fun x hx hk => hy' ⟨x, hk, hx⟩⟩

/-- Shrink the prescribed neighborhood so that the map is injective and
the determinant has the same sign as at the zero. -/
private theorem inverse_chart (G : (N → ℝ) → (N → ℝ)) (hg : ContDiff ℝ ∞ G)
    {z : N → ℝ} (hz : G z = 0) (hn : (fderiv ℝ G z).det ≠ 0)
    {U : Set (N → ℝ)} (hu : U ∈ 𝓝 z) :
    ∃ W : Set (N → ℝ), z ∈ W ∧ IsOpen W ∧ W ⊆ U ∧ InjOn G W ∧ G '' W ∈ 𝓝 0 ∧
      ∀ x ∈ W, (fderiv ℝ G x).det =
        (if 0 < (fderiv ℝ G z).det then (1 : ℝ) else -1) * |(fderiv ℝ G x).det| := by
  let e := (LinearMap.equivOfDetNeZero (fderiv ℝ G z).toLinearMap hn).toContinuousLinearEquiv
  have he : HasStrictFDerivAt G (e : (N → ℝ) →L[ℝ] (N → ℝ)) z :=
    hg.hasStrictFDerivAt (by simp)
  let f := he.toPartialHomeomorph G
  have hf : f.source ∈ 𝓝 z := f.open_source.mem_nhds he.mem_toPartialHomeomorph_source
  have hd : Continuous (fun x => (fderiv ℝ G x).det) :=
    ContinuousLinearMap.continuous_det.comp (hg.continuous_fderiv (by simp))
  have hsign : ∀ᶠ x in 𝓝 z, (fderiv ℝ G x).det =
      (if 0 < (fderiv ℝ G z).det then (1 : ℝ) else -1) * |(fderiv ℝ G x).det| := by
    rcases lt_or_gt_of_ne hn with h | h
    · filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h)] with x hx
      rw [if_neg (not_lt_of_ge h.le), abs_of_neg hx, neg_one_mul, neg_neg]
    · filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with x hx
      rw [if_pos h, abs_of_pos hx, one_mul]
  obtain ⟨W, hW, ho, hzW⟩ := _root_.mem_nhds_iff.mp (inter_mem hu (inter_mem hf hsign))
  refine ⟨W, hzW, ho, fun x hx => (hW hx).1, ?_, ?_, fun x hx => (hW hx).2.2⟩
  · exact f.injOn.mono (fun x hx => (hW hx).2.1)
  · rw [← hz, ← he.map_nhds_eq_of_equiv]
    exact image_mem_map (ho.mem_nhds hzW)

/-- A single inverse chart contributes its orientation whenever its image
contains the support of the normalized density. -/
private theorem chart_integral (G : (N → ℝ) → (N → ℝ)) (hg : ContDiff ℝ ∞ G)
    {W : Set (N → ℝ)} (ho : IsOpen W) (hi : InjOn G W)
    {σ : ℝ} (hs : ∀ x ∈ W, (fderiv ℝ G x).det = σ * |(fderiv ℝ G x).det|)
    (ρ : (N → ℝ) → ℝ) (hρ : ∀ y, y ∉ G '' W → ρ y = 0) (hunit : (∫ y, ρ y) = 1) :
    (∫ x in W, ρ (G x) * (fderiv ℝ G x).det) = σ := by
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := G) (f' := fderiv ℝ G) ho.measurableSet
    (fun x _ => ((hg.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt) hi ρ
  calc
    _ = ∫ x in W, σ * (|(fderiv ℝ G x).det| • ρ (G x)) := by
      apply setIntegral_congr_fun ho.measurableSet
      intro x hx
      change ρ (G x) * (fderiv ℝ G x).det = σ * (|(fderiv ℝ G x).det| • ρ (G x))
      rw [smul_eq_mul, mul_comm (ρ (G x)), ← mul_assoc, ← hs x hx]
    _ = σ := by
      rw [integral_const_mul, ← hchange, setIntegral_eq_integral_of_forall_compl_eq_zero hρ,
        hunit, mul_one]

/-- The signed Jacobian integral of a smooth map with finitely many regular
zeros equals the sum of local signs. The radius of the target neighborhood
works uniformly for all continuous normalized densities supported there. -/
theorem local_integral_smooth (G : (N → ℝ) → (N → ℝ)) (hg : ContDiff ℝ ∞ G)
    (s : Finset (N → ℝ)) (hs : ∀ z, z ∈ s ↔ G z = 0)
    (hn : ∀ z ∈ s, (fderiv ℝ G z).det ≠ 0)
    (R : ℝ) (_hr : 0 < R) (hR : ∀ z ∈ s, ‖z‖ < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : (N → ℝ) → ℝ, Continuous ρ →
      (∀ y, δ ≤ ‖y‖ → ρ y = 0) → (∫ y, ρ y) = 1 →
      (∫ x in Metric.ball 0 R, ρ (G x) * (fderiv ℝ G x).det) =
        ∑ z ∈ s, if 0 < (fderiv ℝ G z).det then (1 : ℝ) else -1 := by
  classical
  obtain ⟨U, hU, hdis⟩ := s.finite_toSet.t2_separation
  have hnb (z) (hz : z ∈ s) : U z ∩ ball (0 : N → ℝ) R ∈ 𝓝 z :=
    inter_mem ((hU z).2.mem_nhds (hU z).1)
      (isOpen_ball.mem_nhds (by simpa using hR z hz))
  choose! W hW hopen hsub hinj him hsign using
    fun z (hz : z ∈ s) => inverse_chart G hg ((hs z).mp hz) (hn z hz) (hnb z hz)
  have hpair : (s : Set (N → ℝ)).PairwiseDisjoint W := by
    intro i hi j hj hij
    exact (hdis hi hj hij).mono ((hsub i hi).trans inter_subset_left)
      ((hsub j hj).trans inter_subset_left)
  let D := ⋃ z ∈ s, W z
  have ho : IsOpen D := isOpen_iUnion fun z => isOpen_iUnion (hopen z)
  have hsW (z) (hz : z ∈ s) : W z ⊆ ball (0 : N → ℝ) R :=
    (hsub z hz).trans inter_subset_right
  have hD : D ⊆ ball (0 : N → ℝ) R := iUnion₂_subset hsW
  -- Away from the inverse charts compactness separates the image from zero.
  let K := closedBall (0 : N → ℝ) R \ D
  have hk : IsCompact K := (isCompact_closedBall _ _).diff ho
  have hzero : (0 : N → ℝ) ∉ G '' K := by
    rintro ⟨x, hx, h⟩
    exact hx.2 (mem_iUnion₂.mpr ⟨x, (hs x).mpr h, hW x ((hs x).mpr h)⟩)
  have hgood : (⋂ z ∈ s, G '' W z) ∈ 𝓝 (0 : N → ℝ) :=
    (Filter.biInter_mem s.finite_toSet).mpr him
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ((hk.image hg.continuous).isClosed.isOpen_compl.mem_nhds hzero) hgood)
  refine ⟨δ, hδ, ?_⟩
  intro ρ hρ hvan hunit
  let f := fun x => ρ (G x) * (fderiv ℝ G x).det
  have hc : Continuous f := (hρ.comp hg.continuous).mul
    (ContinuousLinearMap.continuous_det.comp (hg.continuous_fderiv (by simp)))
  have hint : IntegrableOn f (closedBall (0 : N → ℝ) R) volume :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  calc
    _ = ∫ x in D, f x := by
      apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_ball hD
      intro x hx
      have hxK : x ∈ K := ⟨ball_subset_closedBall hx.1, hx.2⟩
      have hG : δ ≤ ‖G x‖ := le_of_not_gt fun h =>
        (hδ' (show G x ∈ ball (0 : N → ℝ) δ by simpa using h)).1 ⟨x, hxK, rfl⟩
      simp [f, hvan _ hG]
    _ = ∑ z ∈ s, ∫ x in W z, f x :=
      integral_finset_biUnion s (fun z hz => (hopen z hz).measurableSet) hpair
        (fun z hz => hint.mono_set ((hsW z hz).trans ball_subset_closedBall))
    _ = _ := by
      refine Finset.sum_congr rfl fun z hz => ?_
      refine chart_integral G hg (hopen z hz) (hinj z hz) (hsign z hz) ρ ?_ hunit
      intro y hy
      exact hvan y (le_of_not_gt fun h => hy
        (mem_iInter₂.mp (hδ' (show y ∈ ball (0 : N → ℝ) δ by simpa using h)).2 z hz))

/-- Specialization to maps made affine near their zeros. -/
theorem local_integral (G : (N → ℝ) → (N → ℝ)) (hg : ContDiff ℝ ∞ G)
    (s : Finset (N → ℝ)) (hs : ∀ z, z ∈ s ↔ G z = 0)
    (_ha : ∀ z ∈ s, ∀ᶠ x in 𝓝 z, G x = fderiv ℝ G z (x - z))
    (hn : ∀ z ∈ s, (fderiv ℝ G z).det ≠ 0)
    (R : ℝ) (hr : 0 < R) (hR : ∀ z ∈ s, ‖z‖ < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : (N → ℝ) → ℝ, Continuous ρ →
      (∀ y, δ ≤ ‖y‖ → ρ y = 0) → (∫ y, ρ y) = 1 →
      (∫ x in Metric.ball 0 R, ρ (G x) * (fderiv ℝ G x).det) =
        ∑ z ∈ s, if 0 < (fderiv ℝ G z).det then (1 : ℝ) else -1 :=
  local_integral_smooth G hg s hs hn R hr hR

end MarkovEquilibrium.Degree

