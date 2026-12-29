import MarkovEquilibrium.Revision.SevenGamma

/-! Rational brackets for the comparisons used in Table 3.
Each witness is a ratio y at which H has passed the proposed
bound while the strictly increasing short-return sum has yet
to reach zero, or conversely for an upper bound. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Game.Scalar
open Shock Set
set_option maxHeartbeats 5000000

variable {x y z c₀ : ℝ} {Γ : ℝ → ℝ}
namespace Graph

lemma lower (g₀ : Graph z Γ) (hz : z ∈ Icc 0.69 0.71) (y : ℝ)
    (hx : x ∈ Icc lo top) (hy : y ∈ Icc lo ell)
    (h : c₀ < H y) (e : J x + G y + 1/1000000000000000 < 0) : c₀ < Γ x := by
  apply h.trans
  rw [← g₀.sign hx hy,F_eq]
  linarith only [e,(fee_bound hz).2]

lemma upper (g₀ : Graph z Γ) (hz : z ∈ Icc 0.69 0.71) (y : ℝ)
    (hx : x ∈ Icc lo top) (hy : y ∈ Icc lo ell)
    (h : H y < c₀) (e : 0 < J x + G y) : Γ x < c₀ := by
  apply lt_trans _ h
  rw [← g₀.pos hx hy,F_eq]
  exact add_pos e (fee_bound hz).1

variable (g₀ : Graph z Γ) (hz : z ∈ Icc 0.69 0.71)
include g₀ hz

lemma gLo : 6.1668 < Γ lo := by
  apply g₀.lower hz (9199999999956761/10000000000000000) <;>
    norm_num [mem_Icc,H,B,J,G,φ,A,m,C,κ,u,floor,P,α,ρ,v₀,lo,top,ell,min_def]

lemma gEll : 6.167 < Γ ell ∧ Γ ell < 6.1673 := by
  constructor
  · apply g₀.lower hz (9199999999957043/10000000000000000) <;>
      norm_num [mem_Icc,H,B,J,G,φ,A,m,C,κ,u,floor,P,α,ρ,v₀,lo,top,ell,min_def]
  · apply g₀.upper hz (9199999999957239/10000000000000000) <;>
      norm_num [mem_Icc,H,B,J,G,φ,A,m,C,κ,u,floor,P,α,ρ,v₀,lo,top,ell,min_def]

lemma g96 : 6.181 < Γ 0.96 := by
  apply g₀.lower hz (9199999999975450/10000000000000000) <;>
    norm_num [mem_Icc,H,B,J,G,φ,A,m,C,κ,u,floor,P,α,ρ,v₀,lo,top,ell,min_def]

lemma g97 : Γ 0.97 < 6.187 := by
  apply g₀.upper hz (9199999999982359/10000000000000000) <;>
    norm_num [mem_Icc,H,B,J,G,φ,A,m,C,κ,u,floor,P,α,ρ,v₀,lo,top,ell,min_def]

lemma g99 : 6.195 < Γ 0.99 := by
  apply g₀.lower hz (9199999999993725/10000000000000000) <;>
    norm_num [mem_Icc,H,B,J,G,φ,A,m,C,κ,u,floor,P,α,ρ,v₀,lo,top,ell,min_def]

lemma g101 : Γ 1.01 < 6.205 := by
  apply g₀.upper hz (9200000000006157/10000000000000000) <;>
    norm_num [mem_Icc,H,B,J,G,φ,A,m,C,κ,u,floor,P,α,ρ,v₀,lo,top,ell,min_def]

lemma g102 : 6.206 < Γ 1.02 := by
  apply g₀.lower hz (9200000000009538/10000000000000000) <;>
    norm_num [mem_Icc,H,B,J,G,φ,A,m,C,κ,u,floor,P,α,ρ,v₀,lo,top,ell,min_def]

lemma g117 : 6.205 < Γ 1.17 := by
  apply g₀.lower hz (9200000000010067/10000000000000000) <;>
    norm_num [mem_Icc,H,B,J,G,φ,A,m,C,κ,u,floor,P,α,ρ,v₀,lo,top,ell,min_def]

lemma g120 : 6.187 < Γ 1.2 ∧ Γ 1.2 < 6.195 := by
  constructor
  · apply g₀.lower hz (9199999999987404/10000000000000000) <;>
      norm_num [mem_Icc,H,B,J,G,φ,A,m,C,κ,u,floor,P,α,ρ,v₀,lo,top,ell,min_def]
  · apply g₀.upper hz (9199999999992622/10000000000000000) <;>
      norm_num [mem_Icc,H,B,J,G,φ,A,m,C,κ,u,floor,P,α,ρ,v₀,lo,top,ell,min_def]

lemma g124 : Γ 1.24 < 6.167 := by
  apply g₀.upper hz (9199999999953820/10000000000000000) <;>
    norm_num [mem_Icc,H,B,J,G,φ,A,m,C,κ,u,floor,P,α,ρ,v₀,lo,top,ell,min_def]

lemma gTop : Γ top < 6.126 := by
  apply g₀.upper hz (9199999999900001/10000000000000000) <;>
    norm_num [mem_Icc,H,B,J,G,φ,A,m,C,κ,u,floor,P,α,ρ,v₀,lo,top,ell,min_def]

end Graph

lemma qLo : 6.1263 < Q lo := by
  norm_num [Q,σ,B,m,C,κ,u,floor,P,α,ρ,lo,top,ell,min_def]

lemma qEll : Q ell < 6.1274 := by
  norm_num [Q,σ,B,m,C,κ,u,floor,P,α,ρ,lo,top,ell,min_def]

lemma q96 : Q 0.96 < 6.1668 := by
  norm_num [Q,σ,B,m,C,κ,u,floor,P,α,ρ,lo,top,ell,min_def]

lemma q97 : 6.1673 < Q 0.97 := by
  norm_num [Q,σ,B,m,C,κ,u,floor,P,α,ρ,lo,top,ell,min_def]

lemma q99 : Q 0.99 < 6.1902 := by
  norm_num [Q,σ,B,m,C,κ,u,floor,P,α,ρ,lo,top,ell,min_def]

lemma q101 : 6.21 < Q 1.01 ∧ Q 1.01 < 6.2102 := by
  norm_num [Q,σ,B,m,C,κ,u,floor,P,α,ρ,lo,top,ell,min_def]

lemma q102 : Q 1.02 < 6.2205 := by
  norm_num [Q,σ,B,m,C,κ,u,floor,P,α,ρ,lo,top,ell,min_def]

lemma q109 : 6.298 < Q 1.09 := by
  norm_num [Q,σ,B,m,C,κ,u,floor,P,α,ρ,lo,top,ell,min_def]

lemma q117 : 6.3988 < Q 1.17 := by
  norm_num [Q,σ,B,m,C,κ,u,floor,P,α,ρ,lo,top,ell,min_def]

lemma q120 : 6.439 < Q 1.2 ∧ Q 1.2 < 6.4401 := by
  norm_num [Q,σ,B,m,C,κ,u,floor,P,α,ρ,lo,top,ell,min_def]

lemma q124 : Q 1.24 < 6.4977 := by
  norm_num [Q,σ,B,m,C,κ,u,floor,P,α,ρ,lo,top,ell,min_def]

lemma qTop : Q top < 6.559 := by
  norm_num [Q,σ,B,m,C,κ,u,floor,P,α,ρ,lo,top,ell,min_def]

end MarkovEquilibrium.Revision.Seven.Game.Scalar
