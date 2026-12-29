import MarkovEquilibrium.Revision.SevenRun

/-! Scalar interface for the ordering argument in Appendix B.3.
The variable W denotes V₂, including the factor 1-q. H is the inverse
short-return quantity, so H(y) = v is the zero-wealth equation (59). -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Game
open Shock Set
def lo : ℝ := 91999999/100000000
def ell : ℝ := 921/1000
def top : ℝ := 128/100
def Xhat : ℝ := 11898873/10000000
def H (y : ℝ) := -(5/6) * B b y
def F (z x y : ℝ) := φ x + ρ * (A d (min x ell) + 9/10 * A b y v₀) + δ * R z
def Q (x : ℝ) := (3/4) * σ x + ρ * B d (min x ell)

/-- Reachable ratios after adjustment at a, together with both wealth
equations (68) and (69) and the two last long-return equations. -/
structure System where
  S : Set ℝ
  next : ℝ → ℝ
  y : ℝ → ℝ
  V : ℝ → ℝ
  W : ℝ → ℝ
  z : ℝ
  a7 : ℝ
  bz : z ∈ Icc (69/100) (71/100)
  ba : a7 ∈ Icc (99/100) 1
  long : next a7 ∈ S
  long_up : a7 ≤ next a7
  long_zero : a7 < next a7 → V (next a7) = 0
  eq81 : A g a7 + 9/10 * V (next a7) = 0
  eq82 : B f z + 9/10 * (B g a7 + 6/5 * W (next a7)) = 0
  range : ∀ x ∈ S, x ∈ Icc lo 6
  bounded : ∃ C : ℝ, ∀ x ∈ S, V x ≤ C
  nn : ∀ x ∈ S, 0 ≤ V x
  wb : ∀ x ∈ S, 0 ≤ W x ∧ W x ≤ 40
  repeat_mem : ∀ x ∈ S, next x ∈ S
  repeat_up : ∀ x ∈ S, x ≤ next x
  repeat_zero : ∀ x ∈ S, x < next x → V (next x) = 0
  short_mem : ∀ x ∈ S, next (y x) ∈ S
  short_up : ∀ x ∈ S, y x ≤ next (y x)
  short_zero : ∀ x ∈ S, y x < next (y x) → V (next (y x)) = 0
  yrange : ∀ x ∈ S, y x ∈ Ico lo ell
  down : ∀ x ∈ S, y x ≤ x
  forget : ∀ x ∈ S, ell ≤ x → y x = y ell
  b_nn : ∀ x ∈ S, H (y x) ≤ W (next (y x))
  b_zero : ∀ x ∈ S, y x < min x ell → H (y x) = W (next (y x))
  eq68 : ∀ x ∈ S, V x = F z x (y x) + 1/4 * V (next x) + ρ * (9/10)^2 * V (next (y x))
  eq69 : ∀ x ∈ S, W x = 3/4 * Q x + 1/4 * W (next x) +
    ρ * (9/10)^2 * (W (next (y x)) - H (y x))


/-- Scalar facts needed for the combinatorial argument. -/
structure Geometry (z : ℝ) (Γ : ℝ → ℝ) (peak : ℝ) : Prop where
  Hmono : StrictMonoOn H (Icc lo ell)
  Qmono : StrictMonoOn Q (Icc lo 6)
  sign : ∀ x ∈ Icc lo top, ∀ y ∈ Icc lo ell, F z x y < 0 ↔ H y < Γ x
  zero : ∀ x ∈ Icc lo top, ∀ y ∈ Icc lo ell, F z x y = 0 ↔ H y = Γ x
  diag : StrictMonoOn (fun x => F z x x) (Icc lo ell)
  high : ∀ y ∈ Icc lo ell, StrictMonoOn (fun x => F z x y) (Icc top 6)
  peak_range : peak ∈ Icc (109/100) (111/100)
  inc : StrictMonoOn Γ (Icc lo peak)
  dec : StrictAntiOn Γ (Icc peak top)
  gap : StrictAntiOn (fun x => Γ x - Q x) (Icc ell top)
  gLo : 6.1668 < Γ lo
  gEll : 6.167 < Γ ell ∧ Γ ell < 6.1673
  g96 : 6.181 < Γ 0.96
  g97 : Γ 0.97 < 6.187
  g99 : 6.195 < Γ 0.99
  g101 : Γ 1.01 < 6.205
  g102 : 6.206 < Γ 1.02
  g117 : 6.205 < Γ 1.17
  g120 : 6.187 < Γ 1.2 ∧ Γ 1.2 < 6.195
  g124 : Γ 1.24 < 6.167
  gTop : Γ top < 6.126
  qLo : 6.1263 < Q lo
  qEll : Q ell < 6.1274
  q96 : Q 0.96 < 6.1668
  q97 : 6.1673 < Q 0.97
  q99 : Q 0.99 < 6.1902
  q101 : 6.21 < Q 1.01 ∧ Q 1.01 < 6.2102
  q102 : Q 1.02 < 6.2205
  q109 : 6.298 < Q 1.09
  q117 : 6.3988 < Q 1.17
  q120 : 6.439 < Q 1.2 ∧ Q 1.2 < 6.4401
  q124 : Q 1.24 < 6.4977
  qTop : Q top < 6.559
  match_X : Γ Xhat = Γ 1
  ref_lo : Γ 1 < Q 1 ↔ z < 0.7
  ref_hi : Q 1 < Γ 1 ↔ 0.7 < z
  phi_bound : ∀ x ∈ Icc 0.99 1, φ x - φ 1 ≤ 1 - x

end MarkovEquilibrium.Revision.Seven.Game
