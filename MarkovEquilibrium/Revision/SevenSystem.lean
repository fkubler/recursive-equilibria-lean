import MarkovEquilibrium.Revision.SevenShort
/-! Elimination of the five intervening states in Appendix B.3.
No regularity of the original Markov policy is needed. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Policy
open Shock Game Set
variable (p : Policy)

def system : Game.System where
  S := p.S
  next := p.L a
  y := p.Y
  V := p.V
  W := p.W
  z := p.z
  a7 := p.a7
  bz := p.zrange
  ba := (p.at_g p.zmem).1
  long := (p.after_g p.zmem).1
  long_up := (p.after_g p.zmem).2.1
  long_zero := (p.after_g p.zmem).2.2
  eq81 := by
    exact (p.g₁ p.a7mem).symm.trans (p.at_g p.zmem).2
  eq82 := by
    have he : B f p.z + 9/10*p.Z₂ g p.a7 = 0 := (p.f₂ p.zmem).symm.trans p.fall_f
    rw [p.g₂ p.a7mem] at he
    unfold W
    linarith only [he]
  range := fun _ => p.interval
  bounded := by
    obtain ⟨K,hK⟩ := p.bound
    exact ⟨K,fun _ hx => (hK hx.1).1⟩
  nn := fun _ hx => p.nn₁ hx.1
  wb := fun _ hx => ⟨mul_nonneg (by norm_num) (p.nn₂ hx.1),p.W_le hx⟩
  repeat_mem := fun _ hx => (p.at_a hx.1 aa hx.2).1
  repeat_up := fun _ hx => (p.at_a hx.1 aa hx.2).2.1
  repeat_zero := fun _ hx => p.up hx.1 aa
  short_mem := fun _ hx => (p.short hx).1
  short_up := fun _ hx => (p.short hx).2.1
  short_zero := fun _ hx => (p.short hx).2.2
  yrange := fun _ => p.yy
  down := fun _ hx => (p.eq_b hx).symm.trans_le ((p.b_bounds hx).2.trans (p.d_bounds hx).2)
  forget := fun x _ h => by simp only [Y,min_eq_right h,min_self]
  b_nn := by
    intro x hx
    have h := p.bmem hx
    linarith only [p.eq66 h,p.nn₂ h]
  b_zero := by
    intro x hx lt
    have h : p.L b (p.L d x) < p.L d x := (p.eq_b hx).trans_lt (lt.trans_eq (p.eq_d hx).symm)
    have he := p.down (p.step hx.1 ad) db h
    rw [p.eq_b hx,p.eq66 (p.bmem hx)] at he
    linarith only [he]
  eq68 := fun _ => p.eq68
  eq69 := fun _ => p.eq69

end MarkovEquilibrium.Revision.Seven.Policy
