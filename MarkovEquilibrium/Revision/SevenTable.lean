import MarkovEquilibrium.Revision.SevenRun

noncomputable section
namespace MarkovEquilibrium.Revision.Seven
open Model Shock
set_option maxHeartbeats 1800000

inductive Label | lo | hi | cl | ch | sh | ret | long | on | last
  deriving DecidableEq, Fintype
open Label
def step : Label → Shock → Label
  | hi, a | last, a => hi
  | _, a => lo
  | hi, c | ch, c => ch
  | _, c => cl
  | _, b => ret
  | _, d => sh
  | _, e => long
  | _, f => on
  | _, g => last

def st : Label → Shock
  | lo | hi => a
  | cl | ch => c
  | sh => d
  | ret => b
  | long => e
  | on => f
  | last => g

lemma st_step (l : Label) (s : Shock) : st (step l s) = s := by
  cases l <;> cases s <;> rfl

namespace Run
variable (r : Run)
def t : Label → ℝ
  | lo | cl => r.x
  | hi | ch => r.X
  | sh => 921/1000
  | ret => r.y
  | long => 4/5
  | on => r.z
  | last => 1

def Z : Bool → Label → ℝ
  | false, lo | false, hi | false, last => 0
  | false, cl => (A c r.x + 9/10 * P c d * L r.v r.y) / (1 - 9/10 * P c c)
  | false, ch => (A c r.X + 9/10 * P c d * L r.v r.y) / (1 - 9/10 * P c c)
  | false, sh => L r.v r.y
  | false, ret => A b r.y r.v
  | false, long => R r.z
  | false, on => A f r.z
  | true, lo => σ r.x
  | true, hi => σ r.X
  | true, cl => B c r.x / (1 - 9/10 * P c c)
  | true, ch => B c r.X / (1 - 9/10 * P c c)
  | true, last => D r.X
  | true, _ => 0

lemma tp (l : Label) : 0 < r.t l := by
  cases l <;> simp only [t] <;> linarith [r.xlo,r.Xhi,r.ylo,r.zlo]

lemma Znn (i : Bool) (l : Label) : 0 ≤ r.Z i l := by
  have hl : 0 < L r.v r.y := add_pos (by norm_num [A, m, C, floor, κ, u])
    (mul_pos (by norm_num) r.ab)
  have hr : 0 < R r.z := add_pos (by norm_num [A, m, C, floor, κ, u])
    (mul_pos (by norm_num) r.af)
  have hd : 0 < D r.X := add_pos (by norm_num [B, m, C, floor, κ, u])
    (mul_pos (by norm_num) r.sX)
  have h₁ := r.ac
  have h₂ := r.aC
  have h₃ := r.bc
  have h₄ := r.bC
  have h₅ := r.sx
  have h₆ := r.sX
  have h₇ := r.ab
  have h₈ := r.af
  cases i <;> cases l <;> norm_num [Z,P] <;> positivity

lemma comp (l : Label) (s : Shock) (hp : 0 < P (st l) s) :
    (r.t l < r.t (step l s) → r.Z false (step l s) = 0) ∧
    (r.t (step l s) < r.t l → r.Z true (step l s) = 0) := by
  cases l <;> cases s <;> norm_num [st, P] at hp
  all_goals norm_num [step,t,Z] <;> intros <;> exfalso <;>
    linarith [r.xlo,r.Xhi,r.yhi,r.zhi]


def surplus (i : Bool) (l : Label) :=
  if i then B (st l) (r.t l) else A (st l) (r.t l) r.v

lemma recZ (i : Bool) (l : Label) :
    r.Z i l = r.surplus i l + 9/10 * ∑ s, P (st l) s * r.Z i (step l s) := by
  have ha (s : Shock) (x : ℝ) (h : s ≠ b) : A s x r.v = A s x 0 := by
    cases s <;> first | rfl | contradiction
  have e1 := r.e₁
  have e2 := r.e₂
  have e3 := r.e₃
  have e4 := r.e₄
  have h1 : A g 1 = 0 := by norm_num [A, m, C, floor, u, κ]
  have h2 : B d (921/1000) = 0 := by norm_num [B, m, C, floor, u, κ]
  have h3 : B e (4/5) = 0 := by norm_num [B, m, C, floor, u, κ]
  norm_num [φ, α, ρ, δ, P] at e1 e2
  rw [sum_shock]
  cases i <;> cases l <;>
    norm_num [Z,surplus,st,step,t, P,(fun z => ha a z (by decide)),(fun z => ha c z (by decide)),(fun z => ha d z (by decide)),(fun z => ha e z (by decide)),(fun z => ha f z (by decide)),(fun z => ha g z (by decide)),h1,h2,h3]
  all_goals first
    | exact (eq_comm.mp e3)
    | exact (eq_comm.mp e4)
    | linarith only [e1,e2]
    | norm_num [D,L,R,σ,α,P] <;> ring

end Run
end MarkovEquilibrium.Revision.Seven
