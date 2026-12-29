import MarkovEquilibrium.Revision.SevenData

/-! The two return equations and two zero-wealth equations. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven
open Model Shock
set_option maxHeartbeats 2400000
def A (s : Shock) (x : ℝ) (v : ℝ := 0) :=
  m s x / x^3 * (C s x false - floor v s false)
def B (s : Shock) (x : ℝ) :=
  m s x * (C s x true - floor 0 s true)
def α := (9/10 : ℝ) * P a c / (1 - 9/10 * P c c)
def ρ := (9/10 : ℝ) * (P a d + α * P c d)
def δ := (9/10 : ℝ) * P a e
def φ (x : ℝ) := A a x + α * A c x
def σ (x : ℝ) := (B a x + α * B c x) / (1 - 9/10 * P a a)
def L (v y : ℝ) := A d (921/1000) + 9/10 * A b y v
def R (z : ℝ) := A e (4/5) + 9/10 * A f z
def D (x : ℝ) := B g 1 + 9/10 * σ x

structure Run where
  v : ℝ
  x : ℝ
  X : ℝ
  y : ℝ
  z : ℝ
  feasible : Feasible v
  xlo : 921/1000 < x
  xX : x < X
  Xhi : 1 < X
  ylo : 4/5 < y
  yhi : y < 921/1000
  zlo : 0 < z
  zhi : z < 4/5
  ac : 0 < A c x
  aC : 0 < A c X
  bc : 0 < B c x
  bC : 0 < B c X
  sx : 0 < σ x
  sX : 0 < σ X
  ab : 0 < A b y v
  af : 0 < A f z
  e₁ : φ x + ρ * L v y + δ * R z = 0
  e₂ : φ X = φ x
  e₃ : B b y + 9/10 * σ x = 0
  e₄ : B f z + 9/10 * D X = 0

def base : Run where
  v := v₀
  x := 1
  X := 11898873/10000000
  y := 92/100
  z := 7/10
  feasible := by norm_num [Feasible, floor, v₀]
  xlo := by norm_num
  xX := by norm_num
  Xhi := by norm_num
  ylo := by norm_num
  yhi := by norm_num
  zlo := by norm_num
  zhi := by norm_num
  ac := by norm_num [A, m, C, floor, κ, u]
  aC := by norm_num [A, m, C, floor, κ, u]
  bc := by norm_num [B, m, C, floor, κ, u]
  bC := by norm_num [B, m, C, floor, κ, u]
  sx := by norm_num [σ, B, m, C, floor, κ, u, α, P]
  sX := by norm_num [σ, B, m, C, floor, κ, u, α, P]
  ab := by norm_num [A, m, C, floor, κ, u, v₀]
  af := by norm_num [A, m, C, floor, κ, u]
  e₁ := by norm_num [φ, L, R, ρ, δ, A, m, C, floor, κ, u, α, P, v₀]
  e₂ := by norm_num [φ, A, m, C, floor, κ, u, α, P]
  e₃ := by norm_num [σ, B, m, C, floor, κ, u, α, P]
  e₄ := by norm_num [D, σ, B, m, C, floor, κ, u, α, P]

end MarkovEquilibrium.Revision.Seven
