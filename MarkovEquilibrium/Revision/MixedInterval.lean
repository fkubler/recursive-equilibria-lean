import MarkovEquilibrium.Revision.MixedDynamics
import MarkovEquilibrium.TwoAcyclic

/-! The interval obstruction in Proposition 2(b), in the positive coordinate
x = exp(k/3). Nonnegativity, the wealth equations and complementarity suffice.
No bound, regularity or strict separation of endpoints is assumed. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Mixed
open Shock TwoAcyclic Set
set_option maxHeartbeats 1500000

structure Interval where
  lower : Shock → ℝ
  upper : Shock → ℝ
  pos : ∀ s, 0 < lower s
  order : ∀ s, lower s ≤ upper s
  W : Shock → ℝ → ℝ
  D : Shock → ℝ → ℝ

namespace Interval
variable (p : Interval)

def adjust (s : Shock) := clamp (p.lower s) (p.upper s)
lemma mem (s : Shock) (x : ℝ) : p.adjust s x ∈ Icc (p.lower s) (p.upper s) :=
  clamp_mem (p.order s) x
lemma positive (s : Shock) (x : ℝ) : 0 < p.adjust s x := (p.pos s).trans_le (p.mem s x).1
lemma fixed (s : Shock) (x : ℝ) : p.adjust s (p.adjust s x) = p.adjust s x :=
  clamp_fixed (p.mem s x)
lemma mono (s : Shock) : Monotone (p.adjust s) := by
  intro x y h
  exact max_le_max le_rfl (min_le_min le_rfl h)

/-- Equations (101) and (102) in the positive state variable of Appendix C.5.
The values W, D are expressed in each household's own marginal-utility units. -/
structure Consistent : Prop where
  nz : ∀ s x, p.adjust s x = x → 0 ≤ p.W s x ∧ 0 ≤ p.D s x
  rec₁ : ∀ s x, p.adjust s x = x →
    p.W s x = A s x / x^3 + 4/5 * ∑ t, P s t * p.W t (p.adjust t x)
  rec₂ : ∀ s x, p.adjust s x = x →
    p.D s x = B s x + 4/5 * ∑ t, P s t * p.D t (p.adjust t x)
  rise : ∀ s x, 0 < x → x < p.adjust s x → p.W s (p.adjust s x) = 0
  fall : ∀ s x, 0 < x → p.adjust s x < x → p.D s (p.adjust s x) = 0

namespace Consistent
variable {p : Interval} (h : p.Consistent)
include h

lemma rise_cap {s : Shock} {x : ℝ} (hx : 0 < x) (he : x < p.adjust s x) :
    A s (p.adjust s x) ≤ 0 := by
  have hz := h.rec₁ s _ (p.fixed s x)
  rw [h.rise s x hx he] at hz
  have np : 0 ≤ 4/5 * ∑ t, P s t * p.W t (p.adjust t (p.adjust s x)) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ =>
      mul_nonneg (E.transition_nonneg s t) (h.nz t _ (p.fixed t _)).1)
  by_contra! hp
  exact (add_pos_of_pos_of_nonneg (div_pos hp (pow_pos (p.positive s x) _)) np).ne hz

lemma fall_cap {s : Shock} {x : ℝ} (hx : 0 < x) (he : p.adjust s x < x) :
    B s (p.adjust s x) ≤ 0 := by
  have hz := h.rec₂ s _ (p.fixed s x)
  rw [h.fall s x hx he] at hz
  have np : 0 ≤ 4/5 * ∑ t, P s t * p.D t (p.adjust t (p.adjust s x)) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ =>
      mul_nonneg (E.transition_nonneg s t) (h.nz t _ (p.fixed t _)).2)
  linarith only [np,hz]

lemma bounds_a {x : ℝ} (hx : 94/100 ≤ x) (hu : x ≤ 6) :
    x ≤ p.adjust a x ∧ p.adjust a x ≤ 6 := by
  constructor
  · by_contra! he
    apply not_lt.mpr (h.fall_cap (by linarith) he)
    unfold B
    apply mul_pos (mul_pos (κ_pos _) (pow_pos
      (add_pos one_pos (mul_pos (u_pos _) (p.positive a x))) _))
    norm_num [e,u]
    linarith
  · by_contra! he
    apply not_lt.mpr (h.rise_cap (by linarith) (hu.trans_lt he))
    unfold A
    apply mul_pos (mul_pos (κ_pos _) (pow_pos
      (add_pos one_pos (mul_pos (u_pos _) (p.positive a x))) _))
    norm_num [e,u]
    linarith

lemma bounds_b : 94/100 ≤ p.adjust b 6 ∧ p.adjust b 6 ≤ 6 := by
  constructor
  · by_contra! he
    apply not_lt.mpr (h.fall_cap (s := b) (x := 6) (by norm_num) (by linarith))
    unfold B
    apply mul_pos (mul_pos (κ_pos _) (pow_pos
      (add_pos one_pos (mul_pos (u_pos _) (p.positive b 6))) _))
    norm_num [e,u]
    linarith
  · by_contra! he
    exact not_lt.mpr (h.rise_cap (by norm_num) he) (A_b_pos (by linarith))

lemma keep_c {x : ℝ} (hx : 94/100 ≤ x) (hu : x ≤ 6) : p.adjust c x = x := by
  rcases lt_trichotomy (p.adjust c x) x with he | he | he
  · exfalso
    apply not_lt.mpr (h.fall_cap (by linarith) he)
    unfold B
    apply mul_pos (mul_pos (κ_pos _) (pow_pos
      (add_pos one_pos (mul_pos (u_pos _) (p.positive c x))) _))
    norm_num [e,u]
    linarith
  · exact he
  · exact (not_lt.mpr (h.rise_cap (by linarith) he) (A_c_pos (hx.trans he.le))).elim

/-- Eliminate the absorbing state and the next visit to b. -/
lemma formula_W {x y : ℝ} (hx : 94/100 ≤ x) (hu : x ≤ 6)
    (ha : p.adjust a x = x) (hb : p.adjust b x = y) :
    p.W a x = F x y + 2/125 * p.W a (p.adjust a y) := by
  have hc := h.keep_c hx hu
  have e1 := h.rec₁ a x ha
  have e2 := h.rec₁ b y (hb ▸ p.fixed b x)
  have e3 := h.rec₁ c x hc
  simp only [sum_shock,P,zero_mul,one_mul,hb,hc] at e1 e2 e3
  unfold F R
  simp only [div_eq_mul_inv,mul_inv] at e1 e2 e3 ⊢
  linear_combination e1 + (1/50)*e2 + (39/10)*e3

lemma formula_D {x y : ℝ} (hx : 94/100 ≤ x) (hu : x ≤ 6)
    (ha : p.adjust a y = x) (hb : p.adjust b x = y) :
    p.D b y = G x y + 2/125 * p.D b y := by
  have hc := h.keep_c hx hu
  have e1 := h.rec₂ a x (ha ▸ p.fixed a y)
  have e2 := h.rec₂ b y (hb ▸ p.fixed b x)
  have e3 := h.rec₂ c x hc
  simp only [sum_shock,P,zero_mul,one_mul,hb,hc,ha] at e1 e2 e3
  unfold G S
  linear_combination (4/5)*e1 + e2 + (78/25)*e3

/-- The upper projection of b and the lower projection of a force a
two-cycle. Taking the projection of 6 finds the cycle directly. -/
lemma endpoints :
    p.adjust a (19/20) = 1 ∧ p.adjust b 6 = 19/20 ∧ p.W a 1 = 0 := by
  set y := p.adjust b 6
  set x := p.adjust a y
  obtain ⟨yl,yu⟩ := h.bounds_b
  obtain ⟨yx,xu⟩ := h.bounds_a yl yu
  have xl : 94/100 ≤ x := yl.trans yx
  have fy : p.adjust b y = y := p.fixed b 6
  have fx : p.adjust a x = x := p.fixed a y
  have hb : p.adjust b x = y :=
    le_antisymm (p.mono b xu) (fy.symm.le.trans (p.mono b yx))
  have hw := h.formula_W xl xu fx hb
  have hd := h.formula_D xl xu rfl hb
  change p.W a x = F x y + 2/125 * p.W a x at hw
  have hf : 0 ≤ F x y := by linarith only [hw,(h.nz a x fx).1]
  have hg : 0 ≤ G x y := by linarith only [hd,(h.nz b y fy).2]
  have lx : 1 ≤ x := le_of_not_gt fun he => not_le_of_gt (below xl he yl hg) hf
  have uy : y < 1 := lt_of_not_ge fun he => not_le_of_gt (G_right xl xu he) hg
  have h0 : p.W a x = 0 := h.rise a y (by linarith) (uy.trans_le lx)
  have h1 := h.fall b x (by linarith) (hb.trans_lt (uy.trans_le lx))
  rw [hb] at h1
  obtain ⟨ex,ey⟩ := only_cycle xl xu yl (by linarith only [hw,h0]) (by linarith only [hd,h1])
  refine ⟨?_,ey,ex ▸ h0⟩
  rw [← ey]
  exact ex

lemma impossible : False := by
  obtain ⟨ha,hb,w⟩ := h.endpoints
  have hin := p.mem a (19/20)
  rw [ha] at hin
  have hu := (h.bounds_a (x := 6) (by norm_num) le_rfl).1.trans (p.mem a 6).2
  have fixed_a : p.adjust a (101/100) = 101/100 :=
    clamp_fixed ⟨hin.1.trans (by norm_num),le_trans (by norm_num) hu⟩
  have fy : p.adjust b (19/20) = 19/20 := hb ▸ p.fixed b 6
  have fixed_b : p.adjust b (101/100) = 19/20 :=
    le_antisymm ((p.mono b (by norm_num : 101/100 ≤ (6:ℝ))).trans hb.le)
      (fy.symm.le.trans (p.mono b (by norm_num)))
  have hw := h.formula_W (by norm_num) (by norm_num) fixed_a fixed_b
  rw [ha,w,F_eq (by norm_num) (by norm_num),sub_self,zero_mul,add_zero,mul_zero,add_zero] at hw
  have hn := (h.nz a _ fixed_a).1
  rw [hw] at hn
  exact not_le_of_gt (mul_neg_of_pos_of_neg (by norm_num : 0 < (101:ℝ)/100 - 1)
    (H_neg (by norm_num) le_rfl)) hn

end Consistent
end Interval
end MarkovEquilibrium.Revision.Mixed
