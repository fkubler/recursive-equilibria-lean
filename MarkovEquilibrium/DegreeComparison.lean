import MarkovEquilibrium.DegreeDensity
import MarkovEquilibrium.DegreeLocal
import MarkovEquilibrium.CompactChange
import MarkovEquilibrium.DegreeDefinitions

/-! A compact change of a smooth map preserves its signed count of regular zeros. -/

namespace MarkovEquilibrium.Degree
open MarkovEquilibrium.FinitePrimitives
open scoped ContDiff

/-- Use the same localizing density in the two inverse-chart formulas.
Its Jacobian primitive reduces the comparison to `compact_change`. -/
theorem compare_smooth {N : Type*} [Fintype N] (f g : (N → ℝ) → (N → ℝ))
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (s t : Finset (N → ℝ)) (hs : ∀ z, z ∈ s ↔ f z = 0) (ht : ∀ z, z ∈ t ↔ g z = 0)
    (hn : ∀ z ∈ s, jacDet f z ≠ 0) (hm : ∀ z ∈ t, jacDet g z ≠ 0)
    (R : ℝ) (he : ∀ x, R ≤ ‖x‖ → f x = g x)
    (S : ℝ) (hp : 0 < S) (hr : R < S)
    (hsR : ∀ z ∈ s, ‖z‖ < S) (htR : ∀ z ∈ t, ‖z‖ < S) :
    (∑ z ∈ s, if 0 < jacDet f z then (1 : ℤ) else -1) =
      ∑ z ∈ t, if 0 < jacDet g z then (1 : ℤ) else -1 := by
  obtain ⟨a, ha, hA⟩ := local_integral_smooth f hf s hs hn S hp hsR
  obtain ⟨b, hb, hB⟩ := local_integral_smooth g hg t ht hm S hp htR
  obtain ⟨ρ, Φ, hc, hz, hi, hΦ, hd⟩ := density N (lt_min ha hb)
  have hu := hA ρ hc (fun y hy => hz y ((min_le_left a b).trans hy)) hi
  have hv := hB ρ hc (fun y hy => hz y ((min_le_right a b).trans hy)) hi
  have heq := compact_change (Φ ∘ f) (Φ ∘ g) (hΦ.comp hf) (hΦ.comp hg)
    R (fun x hx => congrArg Φ (he x hx)) S hr
  simp_rw [hd f hf, hd g hg] at heq
  rw [hu, hv] at heq
  apply Int.cast_injective (α := ℝ)
  push_cast
  exact heq

end MarkovEquilibrium.Degree
