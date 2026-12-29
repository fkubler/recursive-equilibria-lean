import MarkovEquilibrium.DegreeApprox
import MarkovEquilibrium.DegreeDefinitions

/-! Relative smoothing near a compact set of regular zeros. -/
noncomputable section
namespace MarkovEquilibrium.Degree

open Filter Set Metric
open scoped Topology ContDiff

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- At finitely many points we can preserve the entire germ of a smooth local selection. -/
theorem smooth_interpolation {Z : Type*} [Finite Z] (z : Z → E) (hz : Function.Injective z)
    (t : E → Set V) (ht : ∀ x, Convex ℝ (t x))
    (L : Z → E → V) (hs : ∀ i, ContDiff ℝ ∞ (L i))
    (hgood : ∀ i, ∀ᶠ x in 𝓝 (z i), L i x ∈ t x)
    (hother : ∀ x, (∀ i, x ≠ z i) → ∃ c : V, ∀ᶠ y in 𝓝 x, c ∈ t y) :
    ∃ G : E → V, ContDiff ℝ ∞ G ∧ (∀ x, G x ∈ t x) ∧
      ∀ i, ∀ᶠ x in 𝓝 (z i), G x = L i x := by
  classical
  have he (i : Z) : ∀ᶠ x in 𝓝 (z i), (∀ᶠ y in 𝓝 x, L i y ∈ t y) ∧
      ∀ j, i ≠ j → dist x (z i) < dist x (z j) := by
    refine (hgood i).eventually_nhds.and (eventually_all.mpr ?_)
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · have hd : dist (z i) (z i) < dist (z i) (z j) := by
        rw [dist_self]
        exact dist_pos.mpr (hz.ne hij)
      have h1 : Continuous (fun x => dist x (z i)) := by fun_prop
      have h2 : Continuous (fun x => dist x (z j)) := by fun_prop
      exact (h1.continuousAt.eventually_lt h2.continuousAt hd).mono fun _ h _ => h
  choose K hmem hk hsub using fun i => exists_mem_nhds_isClosed_subset (he i)
  have hd (x : E) (i j : Z) (hi : x ∈ K i) (hj : x ∈ K j) : i = j := by
    by_contra hij
    exact (asymm ((hsub i hi).2 j hij) ((hsub j hj).2 i (Ne.symm hij)))
  obtain ⟨G,hG,hsel,hK⟩ := smooth_prescribe t ht K hk hd L hs
    (fun i _ hx => (hsub i hx).1)
    (fun x hx => hother x fun i hxi => hx i (hxi.symm ▸ mem_of_mem_nhds (hmem i)))
  refine ⟨G,hG,hsel,fun i => ?_⟩
  filter_upwards [hmem i] with x hx
  exact hK i hx

omit [FiniteDimensional ℝ E] in
/-- At a regular zero, the linearization error is small relative to the value of the map. -/
theorem relative_linearization {F : E → V} {z : E} {e : E ≃L[ℝ] V}
    (hz : F z = 0) (hd : HasFDerivAt F (e : E →L[ℝ] V) z) :
    ∀ᶠ x in 𝓝 z, dist (e (x-z)) (F x) ≤ ‖F x‖ / 2 := by
  have h := hd.isLittleO.trans_isBigO (hd.isBigO_sub_rev e.antilipschitz)
  filter_upwards [h.bound (by norm_num : (0:ℝ) < 1/2)] with x hx
  rw [dist_comm,dist_eq_norm]
  simpa only [hz,sub_zero,one_div,inv_mul_eq_div] using hx

omit [FiniteDimensional ℝ E] in
/-- Linear agreement around a point gives the same derivative there. -/
theorem fderiv_of_linearization {F G : E → V} {z : E}
    (h : ∀ᶠ x in 𝓝 z, G x = fderiv ℝ F z (x-z)) :
    fderiv ℝ G z = fderiv ℝ F z := by
  have hd : HasFDerivAt (fun x => fderiv ℝ F z (x-z)) (fderiv ℝ F z) z := by
    exact (fderiv ℝ F z).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)
  exact (hd.congr_of_eventuallyEq h).fderiv

open MarkovEquilibrium.FinitePrimitives

/-- Pointwise differentiability and a nonsingular derivative suffice at the zeros. -/
def SimpleZeros {N : Type*} [Fintype N] (F : (N → ℝ) → (N → ℝ)) : Prop :=
  ∀ y, F y = 0 → DifferentiableAt ℝ F y ∧ jacDet F y ≠ 0

/-- At each simple zero the norm of the displacement is locally bounded by a
constant times the norm of the image. Thus compactness implies finiteness. -/
theorem simple_zeros_finite {N : Type*} [Fintype N] {F : (N → ℝ) → (N → ℝ)}
    (hk : IsCompact {x | F x = 0}) (hr : SimpleZeros F) :
    Set.Finite {x | F x = 0} := by
  let U := fun y => {x | F x = 0 → x = y}
  have hU (y : N → ℝ) (hy : F y = 0) : U y ∈ 𝓝 y := by
    let e := (LinearMap.equivOfDetNeZero (fderiv ℝ F y).toLinearMap
      (hr y hy).2).toContinuousLinearEquiv
    have hd : HasFDerivAt F (e : (N → ℝ) →L[ℝ] (N → ℝ)) y :=
      (hr y hy).1.hasFDerivAt
    change ∀ᶠ x in 𝓝 y, F x = 0 → x = y
    filter_upwards [(hd.isBigO_sub_rev e.antilipschitz).eq_zero_imp] with x hx
    exact fun h => sub_eq_zero.mp (hx (sub_eq_zero.mpr (h.trans hy.symm)))
  obtain ⟨s,_,hs⟩ := hk.elim_nhds_subcover U hU
  apply s.finite_toSet.subset
  intro z hz
  obtain ⟨y,hy,he⟩ := Set.mem_iUnion₂.mp (hs hz)
  rw [show z = y from he hz]
  exact hy

/-- A continuous map with compact regular zero set admits smooth approximants
that preserve precisely its zeros and equal its linearization near each zero. -/
theorem regular_smoothing {N : Type*} [Fintype N] (F : (N → ℝ) → (N → ℝ))
    (hc : Continuous F) (hk : IsCompact {x | F x = 0}) (hr : SimpleZeros F)
    {ε : ℝ} (he : 0 < ε) :
    ∃ G : (N → ℝ) → (N → ℝ), ContDiff ℝ ∞ G ∧ (∀ x, dist (G x) (F x) < ε) ∧
      (∀ x, G x = 0 ↔ F x = 0) ∧
      ∀ z, F z = 0 → ∀ᶠ x in 𝓝 z, G x = fderiv ℝ F z (x-z) := by
  classical
  let Z := {x // F x = 0}
  letI : Fintype Z := (simple_zeros_finite hk hr).fintype
  let L (z : Z) (x : N → ℝ) := fderiv ℝ F z.val (x-z.val)
  have hs (z : Z) : ContDiff ℝ ∞ (L z) :=
    (fderiv ℝ F z.val).contDiff.comp (contDiff_id.sub contDiff_const)
  let t (x : N → ℝ) := ball (F x) ε ∩ closedBall (F x) (‖F x‖/2)
  have ht (x : N → ℝ) : Convex ℝ (t x) :=
    (convex_ball _ _).inter (convex_closedBall _ _)
  have hgood (z : Z) : ∀ᶠ x in 𝓝 z.val, L z x ∈ t x := by
    let e := (LinearMap.equivOfDetNeZero (fderiv ℝ F z.val).toLinearMap
      (hr z.val z.property).2).toContinuousLinearEquiv
    have hd : HasFDerivAt F (e : (N → ℝ) →L[ℝ] (N → ℝ)) z.val :=
      (hr z.val z.property).1.hasFDerivAt
    have h : dist (L z z.val) (F z.val) < ε := by simp [L,z.property,he]
    exact (((hs z).continuous.dist hc).continuousAt.eventually (gt_mem_nhds h)).and
      (relative_linearization (e := e) z.property hd)
  have hother (x : N → ℝ) (hx : ∀ i : Z, x ≠ i.val) :
      ∃ c : N → ℝ, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    have hne : F x ≠ 0 := fun h => hx ⟨x,h⟩ rfl
    have h1 : Continuous (fun y => dist (F x) (F y)) := continuous_const.dist hc
    have h2 : Continuous (fun y => ‖F y‖ / 2) := hc.norm.div_const _
    have h : dist (F x) (F x) < ‖F x‖ / 2 := by
      rw [dist_self]
      exact half_pos (norm_pos_iff.mpr hne)
    refine ⟨F x,?_⟩
    have hsmall : dist (F x) (F x) < ε := by simpa using he
    filter_upwards [h1.continuousAt.eventually (gt_mem_nhds hsmall),
      h1.continuousAt.eventually_lt h2.continuousAt h] with y hy hy'
    exact ⟨hy,hy'.le⟩
  obtain ⟨G,hG,hsel,hZ⟩ := smooth_interpolation (fun i : Z => i.val)
    Subtype.val_injective t ht L hs hgood hother
  refine ⟨G,hG,fun x => (hsel x).1,fun x => ?_,fun z hz => hZ ⟨z,hz⟩⟩
  have h : dist (G x) (F x) ≤ ‖F x‖ / 2 := (hsel x).2
  constructor
  · intro hzero
    rw [hzero,dist_zero_left] at h
    exact norm_le_zero_iff.mp (by linarith)
  · intro hzero
    rw [hzero,dist_zero_right,norm_zero,zero_div] at h
    exact norm_le_zero_iff.mp h

end MarkovEquilibrium.Degree
