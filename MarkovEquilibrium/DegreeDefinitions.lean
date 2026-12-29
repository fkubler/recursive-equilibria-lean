import Mathlib

/-! Degree at zero on a finite-dimensional real coordinate space. -/

noncomputable section
namespace MarkovEquilibrium.FinitePrimitives
variable {N : Type*} [Fintype N]

/-- A continuous homotopy with zeros confined to a common compact set. -/
def CompactZeroHomotopy (F G : (N → ℝ) → (N → ℝ)) : Prop :=
  ∃ hom : ℝ × (N → ℝ) → (N → ℝ), Continuous hom ∧
    (∀ y, hom (0, y) = F y) ∧ (∀ y, hom (1, y) = G y) ∧
    ∃ K : Set (N → ℝ), IsCompact K ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, hom (t, y) = 0 → y ∈ K

/-- Jacobian in the given coordinates, here log prices. -/
def jacDet (F : (N → ℝ) → (N → ℝ)) (y : N → ℝ) : ℝ :=
  LinearMap.det (fderiv ℝ F y).toLinearMap

def RegularZeros (F : (N → ℝ) → (N → ℝ)) : Prop :=
  ∀ y, F y = 0 → HasStrictFDerivAt F (fderiv ℝ F y) y ∧ jacDet F y ≠ 0

/-- The three usual rules of finite-dimensional Brouwer degree at the origin.
The construction in `DegreeConstruction` proves all three properties.
This record retains the earlier interface for clients that want them bundled. -/
structure DegreeRules (N : Type*) [Fintype N] where
  degree : ((N → ℝ) → (N → ℝ)) → ℤ
  normalization : degree id = 1
  invariance : ∀ F G, CompactZeroHomotopy F G → degree F = degree G
  regular_value : ∀ F, Continuous F → IsCompact {y | F y = 0} → RegularZeros F →
    ∃ s : Finset (N → ℝ), (∀ y, y ∈ s ↔ F y = 0) ∧
      (∑ y ∈ s, if 0 < jacDet F y then (1:ℤ) else -1) = degree F

end MarkovEquilibrium.FinitePrimitives
