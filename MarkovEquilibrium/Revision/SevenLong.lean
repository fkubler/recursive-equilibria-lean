import MarkovEquilibrium.Revision.SevenGame
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Game
open Shock Set
set_option maxHeartbeats 1400000

lemma long_Bpoly (s : Shock) {x : ℝ} (h : 0 < x) :
    B s x = κ s * (1 + u s * x)^2 * (1 - floor 0 s true * (1 + u s * x)) := by
  have hp := (add_pos one_pos (mul_pos (u_pos s) h)).ne'
  simp only [B,m,C,if_true]
  field_simp
  ring

lemma Bg_mono : StrictMonoOn (B g) (Icc 0.99 1) := by
  intro x hx y hy h
  rw [long_Bpoly _ (show 0 < x by linarith [hx.1]),long_Bpoly _ (show 0 < y by linarith [hy.1])]
  norm_num [u,κ,floor]
  have h₁ : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  have h₂ : y^2 ≤ 1 := by nlinarith [hy.1,hy.2]
  have h₃ : x*y ≤ 1 := by nlinarith
  have ht : 0 < 17+7*(x+y)-(x^2+x*y+y^2) := by linarith [hx.1,hy.1]
  linarith only [show 0 < (y-x) * (17+7*(x+y)-(x^2+x*y+y^2)) from mul_pos (sub_pos.mpr h) ht]

lemma Bf_anti : StrictAntiOn (B f) (Icc 0.69 0.71) := by
  intro x hx y hy h
  have he : (59:ℝ)/100 > floor 0 f true ∧ 58/100 < floor 0 f true := by norm_num [floor]
  rw [long_Bpoly _ (show 0 < x by linarith [hx.1]),long_Bpoly _ (show 0 < y by linarith [hy.1])]
  have hp := κ_pos f
  rw [show u f = 1 from rfl,one_mul,one_mul,mul_assoc,mul_assoc (κ f)]
  apply mul_lt_mul_of_pos_left _ hp
  have hh : 2 + x + y < floor 0 f true * ((1+x)^2 + (1+x)*(1+y) + (1+y)^2) := by
    have hq : 8 < (1+x)^2 + (1+x)*(1+y) + (1+y)^2 := by
      nlinarith [hx.1,hy.1,mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.1)]
    nlinarith [hx.2,hy.2,he.2]
  linarith only [mul_lt_mul_of_pos_left hh (sub_pos.mpr h)]


lemma Ag_bound {x : ℝ} (hx : x ∈ Icc 0.99 1) : 10 * (1-x) ≤ -A g x := by
  have hp : 0 < x := by linarith [hx.1]
  have he : -A g x = κ g * (1+x)^2 / (2*x^3) * (1-x) := by
    simp only [A,C,m,κ,u,floor,Bool.false_eq_true,if_false]
    field_simp
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hx.2)
  rw [le_div_iff₀ (by positivity)]
  have hc := pow_le_one₀ hp.le hx.2 (n := 3)
  norm_num [κ]
  nlinarith

end MarkovEquilibrium.Revision.Seven.Game
