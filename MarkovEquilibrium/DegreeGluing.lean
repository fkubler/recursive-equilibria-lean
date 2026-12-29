import MarkovEquilibrium.DegreeSmooth
import MarkovEquilibrium.DegreeShell
import MarkovEquilibrium.DegreeComparison

/-!
# Homotopy invariance of the signed zero count

The endpoints need only be differentiable with invertible derivatives at their
zeros. Read the homotopy across a closed annulus free of zeros. Smoothing the
two ends while preserving their linearizations, then gluing across the annulus,
reduces the comparison to smooth maps that agree outside a ball.
-/

noncomputable section
namespace MarkovEquilibrium.Degree
open FinitePrimitives Filter Metric Set Topology
open scoped ContDiff
variable {N : Type*} [Fintype N]
variable {F G : (N → ℝ) → (N → ℝ)}

/-- Equality of zeros and derivatives at those zeros. -/
private def Preserves (A F : (N → ℝ) → (N → ℝ)) : Prop :=
  (∀ x, A x = 0 ↔ F x = 0) ∧ ∀ x, F x = 0 → jacDet A x = jacDet F x

private theorem glue_endpoints (h : CompactZeroHomotopy F G)
    (hf : SimpleZeros F) (hg : SimpleZeros G) :
    ∃ (R : ℝ) (A B : (N → ℝ) → (N → ℝ)),
      0 < R ∧ ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧
      Preserves A F ∧ Preserves B G ∧
      (∀ x, F x = 0 → ‖x‖ < R) ∧ (∀ x, G x = 0 → ‖x‖ < R) ∧
      (∀ x, R+1 ≤ ‖x‖ → A x = B x) := by
  obtain ⟨⟨cf, kf⟩, cg, kg⟩ := hom_good h
  obtain ⟨R, ε, U, hr, he, hu, rf, rg, ui, uo, hsep⟩ := shell h
  obtain ⟨A, ha, ea, za, da⟩ := regular_smoothing F cf kf hf he
  obtain ⟨C, hc, ec, zc, dc⟩ := regular_smoothing G cg kg hg he
  let u := closedBall (0 : N → ℝ) R
  let v := {x : N → ℝ | R+1 ≤ ‖x‖}
  have hu' (x : N → ℝ) : x ∈ u ↔ ‖x‖ ≤ R := by simp [u]
  have hd : Disjoint u v := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact (not_lt_of_ge ((hu' x).mp hx)) (lt_of_lt_of_le (by linarith : R < R+1) hx')
  have hi (x) (hx : x ∈ u) : dist (C x) (U x) < ε := by
    rw [ui x ((hu' x).mp hx)]
    exact ec x
  have ho (x) (hx : x ∈ v) : dist (A x) (U x) < ε := by
    rw [uo x hx]
    exact ea x
  obtain ⟨B, hb, eb, bi, bo⟩ := smooth_glue U hu u v isClosed_closedBall
    (isClosed_le continuous_const continuous_norm) hd C A hc ha he hi ho
  refine ⟨R, A, B, hr, ha, hb, ⟨za, ?_⟩, ⟨?_, ?_⟩, rf, rg,
    fun x hx => (bo hx).symm⟩
  · intro x hx
    unfold jacDet
    rw [fderiv_of_linearization (F := F) (G := A) (da x hx)]
  · intro x
    by_cases hx : ‖x‖ ≤ R
    · rw [bi ((hu' x).mpr hx), zc]
    have hl := lt_of_not_ge hx
    refine iff_of_false ?_ (fun heq => hx (rg x heq).le)
    intro hzero
    rcases le_total (R+1) ‖x‖ with hv | hv
    · exact hx (rf _ ((za x).mp ((bo hv).symm.trans hzero))).le
    · have hb' := eb x
      rw [hzero, dist_zero_left] at hb'
      exact (not_lt.mpr (hsep x hl.le hv)) hb'
  · intro x hx
    have heq : B =ᶠ[𝓝 x] C := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (rg x hx))]
        with y hy using bi ((hu' y).mpr (le_of_lt hy))
    unfold jacDet
    rw [heq.fderiv_eq, fderiv_of_linearization (F := G) (G := C) (dc x hx)]

/-- A signed count is independent of the representative and of the
enumeration of its zero set. No differentiability along the path is needed. -/
theorem index_invariant (h : CompactZeroHomotopy F G)
    (hf : SimpleZeros F) (hg : SimpleZeros G)
    (s t : Finset (N → ℝ)) (hs : ∀ z, z ∈ s ↔ F z = 0) (ht : ∀ z, z ∈ t ↔ G z = 0) :
    (∑ z ∈ s, if 0 < jacDet F z then (1 : ℤ) else -1) =
      ∑ z ∈ t, if 0 < jacDet G z then (1 : ℤ) else -1 := by
  obtain ⟨R, A, B, hr, ha, hb, ⟨za, da⟩, ⟨zb, db⟩, rf, rg, he⟩ :=
    glue_endpoints h hf hg
  have dA (z) (hz : z ∈ s) := da z ((hs z).mp hz)
  have dB (z) (hz : z ∈ t) := db z ((ht z).mp hz)
  have hA (z) (hz : z ∈ s) : jacDet A z ≠ 0 := by
    rw [dA z hz]
    exact (hf z ((hs z).mp hz)).2
  have hB (z) (hz : z ∈ t) : jacDet B z ≠ 0 := by
    rw [dB z hz]
    exact (hg z ((ht z).mp hz)).2
  have hi := compare_smooth A B ha hb s t (fun z => (hs z).trans (za z).symm)
    (fun z => (ht z).trans (zb z).symm) hA hB (R+1) he (R+2) (by linarith) (by linarith)
    (fun z hz => (rf z ((hs z).mp hz)).trans (by linarith))
    (fun z hz => (rg z ((ht z).mp hz)).trans (by linarith))
  refine Eq.trans ?_ (hi.trans ?_)
  · exact Finset.sum_congr rfl fun z hz => by rw [dA z hz]
  · exact Finset.sum_congr rfl fun z hz => by rw [dB z hz]

end MarkovEquilibrium.Degree
