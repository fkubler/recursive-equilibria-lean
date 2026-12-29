import MarkovEquilibrium.Revision.SevenRun

noncomputable section
namespace MarkovEquilibrium.Revision.Seven
open Model Shock Set

structure Policy where
  reach : Shock → Set ℝ
  L : Shock → ℝ → ℝ
  Z₁ : Shock → ℝ → ℝ
  Z₂ : Shock → ℝ → ℝ
  start : ∃ s x, x ∈ reach s
  pos : ∀ {s x}, x ∈ reach s → 0 < x
  nn₁ : ∀ {s x}, x ∈ reach s → 0 ≤ Z₁ s x
  nn₂ : ∀ {s x}, x ∈ reach s → 0 ≤ Z₂ s x
  bound : ∃ K : ℝ, ∀ {s x}, x ∈ reach s → Z₁ s x ≤ K ∧ Z₂ s x ≤ K
  step : ∀ {s x t}, x ∈ reach s → 0 < P s t → L t x ∈ reach t
  up : ∀ {s x t}, x ∈ reach s → 0 < P s t → x < L t x → Z₁ t (L t x) = 0
  down : ∀ {s x t}, x ∈ reach s → 0 < P s t → L t x < x → Z₂ t (L t x) = 0
  rec₁ : ∀ {s x}, x ∈ reach s → Z₁ s x =
    A s x v₀ + 9/10 * ∑ t, P s t * Z₁ t (L t x)
  rec₂ : ∀ {s x}, x ∈ reach s → Z₂ s x =
    B s x + 9/10 * ∑ t, P s t * Z₂ t (L t x)

end MarkovEquilibrium.Revision.Seven
