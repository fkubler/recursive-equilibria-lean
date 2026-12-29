import MarkovEquilibrium.Revision.ThreeRoots

/-! The parameters in Appendix B.4, Step 4 and the reduced system (91)–(94).
True denotes the first branch and false the second. -/
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots

structure Setup (γ ι : ℝ) where
  d : ℝ
  t : ℝ
  K : ℝ
  θ : ℝ
  D : ℝ
  S₁ : ℝ
  S₂ : ℝ
  risk : 2 < γ
  nn : 0 ≤ ι
  dp : 0 < d
  tp : 0 < t
  kp : 0 < K
  θp : 0 < θ
  Dp : 0 < D
  p₁ : 0 < S₁
  p₂ : 0 < S₂
  share : ι < d/(1+d)
  small : θ < 1-ι
  room : γ*t*D < 1

variable {γ ι : ℝ}
namespace Setup
variable (q : Setup γ ι)

def Ω := 1/q.t
def wa (x y C : ℝ) := x^γ * (q.Ω - ψ γ y - (1-q.θ)*q.Ω*C/x - q.θ*(q.Ω-q.D))
def wc (x y C : ℝ) := x^γ * (q.d*y^γ + ψ γ y) + (1-q.θ)*q.Ω*C*x^(γ-1)

lemma pos : 0 < q.Ω := one_div_pos.mpr q.tp
lemma theta : 0 < 1-q.θ := by linarith [q.small,q.nn]
lemma dom : q.D < q.Ω := by
  rw [Ω,lt_div_iff₀ q.tp]
  linarith only [q.room,mul_pos (sub_pos.mpr ((show (1:ℝ)<2 by norm_num).trans q.risk))
    (mul_pos q.tp q.Dp)]

end Setup

structure Reduced (q : Setup γ ι) (i : Bool) (x y A C : ℝ) : Prop where
  xp : 0 < x
  yp : 0 < y
  a : 1 ≤ A
  c : 1 ≤ C
  domain : ψ γ y < q.Ω
  eq92 : x = 1/(1-q.t*ψ γ y) * (q.θ*A+(1-q.θ)*C)
  eq93 : F γ q.d q.t y = q.K*C/(q.θ*A+(1-q.θ)*C)
  short1 : i = true → q.S₁ ≤ q.wc x y C
  short2 : i = false → q.S₂ ≤ q.wa x y C
  riseC : i = true → 1 < C → q.wc x y C = q.S₁
  riseA : i = true → 1 < A → q.wa x y C = 0
  constC : i = false → C = 1
  bindA : i = false → 1 < A → q.wa x y C = q.S₂

end MarkovEquilibrium.Revision.ThreeRoots
