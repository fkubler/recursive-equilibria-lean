import MarkovEquilibrium.DegreeHomotopy

/-! # Realizing a compact-zero homotopy on a closed annulus -/

namespace MarkovEquilibrium.Degree

open MarkovEquilibrium.FinitePrimitives
open Metric Set

/-- Traverse the homotopy backwards along the radius, outside the common
compact zero set. Compactness separates the image of this shell from zero. -/
theorem shell {N : Type*} [Fintype N] {F G : (N → ℝ) → (N → ℝ)}
    (h : CompactZeroHomotopy F G) :
    ∃ (R ε : ℝ) (U : (N → ℝ) → (N → ℝ)), 0 < R ∧ 0 < ε ∧ Continuous U ∧
      (∀ x, F x = 0 → ‖x‖ < R) ∧ (∀ x, G x = 0 → ‖x‖ < R) ∧
      (∀ x, ‖x‖ ≤ R → U x = G x) ∧ (∀ x, R + 1 ≤ ‖x‖ → U x = F x) ∧
      ∀ x, R ≤ ‖x‖ → ‖x‖ ≤ R + 1 → ε ≤ ‖U x‖ := by
  obtain ⟨H, hc, h0, h1, K, hk, hz⟩ := h
  obtain ⟨R, hr, hR⟩ := hk.isBounded.subset_ball_lt 0 (0 : N → ℝ)
  have hnorm (x) (hx : x ∈ K) : ‖x‖ < R := by simpa using hR hx
  let t (x : N → ℝ) := min 1 (max 0 (R + 1 - ‖x‖))
  have ht (x) : t x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  let U (x) := H (t x, x)
  have hu : Continuous U := by unfold U t; fun_prop
  let A := closedBall (0 : N → ℝ) (R + 1) \ ball 0 R
  have ha : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
  have hzero : (0 : N → ℝ) ∉ U '' A := by
    rintro ⟨x, hx, hux⟩
    exact hx.2 (hR (hz (t x) (ht x) x hux))
  obtain ⟨ε, he, hε⟩ := Metric.mem_nhds_iff.mp
    ((ha.image hu).isClosed.isOpen_compl.mem_nhds hzero)
  refine ⟨R, ε, U, hr, he, hu,
    fun x hx => hnorm x (hz 0 (by simp) x ((h0 x).trans hx)),
    fun x hx => hnorm x (hz 1 (by simp) x ((h1 x).trans hx)), ?_, ?_, ?_⟩
  · intro x hx
    have htx : t x = 1 := min_eq_left (le_max_of_le_right (by linarith))
    simpa only [U, htx] using h1 x
  · intro x hx
    have htx : t x = 0 := by
      unfold t
      rw [max_eq_left (sub_nonpos.mpr hx), min_eq_right zero_le_one]
    simpa only [U, htx] using h0 x
  · intro x hx hy
    have hxa : x ∈ A := ⟨by simpa using hy, by simpa using hx⟩
    exact le_of_not_gt fun hlt =>
      hε (show U x ∈ ball (0 : N → ℝ) ε by simpa using hlt) ⟨x, hxa, rfl⟩

end MarkovEquilibrium.Degree

