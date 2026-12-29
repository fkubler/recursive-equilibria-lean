import MarkovEquilibrium.Revision.SevenGame
import MarkovEquilibrium.Revision.SevenUpper
/-! Direct rational sign and exclusion estimates in Appendix B.3. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Policy
open Shock Game Set
set_option maxHeartbeats 1600000

def r : ℝ := (1 / floor 0 b true - 1) / u b
lemma lr : lo < r := by norm_num [lo,r,floor,u]
lemma re : r < ell := by norm_num [r,floor,u,ell]
lemma rp : 0 < r := (show 0 < lo by norm_num [lo]).trans lr
lemma eh : ell < 99/100 := by norm_num [ell]

variable {x : ℝ}
lemma A_pos (s : Shock) (hx : 0 < x)
    (h : floor v₀ s false * (1+u s*x) < u s*x) : 0 < A s x v₀ := by
  apply mul_pos (div_pos (m_pos _ hx) (pow_pos hx _))
  exact sub_pos.mpr ((lt_div_iff₀ (add_pos one_pos (mul_pos (u_pos s) hx))).mpr h)

lemma B_pos (s : Shock) (hx : 0 < x)
    (h : floor 0 s true * (1+u s*x) < 1) : 0 < B s x := by
  apply mul_pos (m_pos _ hx)
  exact sub_pos.mpr ((lt_div_iff₀ (add_pos one_pos (mul_pos (u_pos s) hx))).mpr h)

lemma B_neg (s : Shock) (hx : 0 < x)
    (h : 1 < floor 0 s true * (1+u s*x)) : B s x < 0 := by
  apply mul_neg_of_pos_of_neg (m_pos _ hx)
  apply sub_neg.mpr
  exact (div_lt_iff₀ (add_pos one_pos (mul_pos (u_pos s) hx))).mpr h

lemma Aa (hx : 6 < x) : 0 < A a x v₀ :=
  A_pos _ (by linarith) (by norm_num [floor,u]; linarith)
lemma Ab (hx : r ≤ x) : 0 < A b x v₀ := by
  apply A_pos _ (rp.trans_le hx)
  norm_num [floor,u,r,v₀] at hx ⊢
  linarith
lemma Ac (hx : r ≤ x) : 0 < A c x v₀ := by
  apply A_pos _ (rp.trans_le hx)
  have h := lr.trans_le hx
  norm_num [floor,u,lo] at h ⊢
  linarith
lemma Ad (hx : r ≤ x) : 0 < A d x v₀ := by
  apply A_pos _ (rp.trans_le hx)
  have h := lr.trans_le hx
  norm_num [floor,u,lo] at h ⊢
  linarith
lemma Ag (hx : 1 < x) : 0 < A g x v₀ :=
  A_pos _ (by linarith) (by norm_num [floor,u]; linarith)

lemma Ba (hx : 0 < x) (hu : x < 6) : 0 < B a x :=
  B_pos _ hx (by norm_num [floor,u]; linarith)
lemma Bb (hx : 0 < x) (hu : x < r) : 0 < B b x := by
  apply B_pos _ hx
  norm_num [floor,u,r] at hu ⊢
  linarith
lemma Bb' (hx : r ≤ x) : B b x ≤ 0 := by
  apply mul_nonpos_of_nonneg_of_nonpos (m_pos _ (rp.trans_le hx)).le
  apply sub_nonpos.mpr
  apply (div_le_iff₀ (add_pos one_pos (mul_pos (u_pos b) (rp.trans_le hx)))).mpr
  norm_num [floor,u,r] at hx ⊢
  linarith
lemma Bc (hx : 0 < x) (hu : x < 6) : 0 < B c x :=
  B_pos _ hx (by norm_num [floor,u]; linarith)
lemma Bd (hx : 0 < x) (hu : x < ell) : 0 < B d x :=
  B_pos _ hx (by norm_num [floor,u,ell] at hu ⊢; linarith)
lemma Bd' (hx : ell < x) : B d x < 0 :=
  B_neg _ (by unfold ell at hx; linarith) (by norm_num [floor,u,ell] at hx ⊢; linarith)
lemma Be (hx : 0 < x) (hu : x < 4/5) : 0 < B e x :=
  B_pos _ hx (by norm_num [floor,u]; linarith)
lemma Be' (hx : 4/5 < x) : B e x < 0 :=
  B_neg _ (by linarith) (by norm_num [floor,u]; linarith)
lemma Bf (hx : 0 < x) (hu : x < 69/100) : 0 < B f x :=
  B_pos _ hx (by norm_num [floor,u]; linarith)

lemma f_exclude (hx : 71/100 ≤ x) : B f x + 9/10*K g < 0 := by
  have hc : C f x true - floor 0 f true ≤ -(1/1000) := by
    rw [sub_le_iff_le_add]
    simp only [C,u,if_true,one_mul]
    rw [div_le_iff₀ (by linarith : 0 < 1+x)]
    norm_num [floor]
    linarith
  have hm : 10^50 ≤ m f x := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith : 1 ≤ 1+x) 3
    norm_num [m,u,κ] at h ⊢
    linarith
  unfold B
  have h := mul_le_mul_of_nonpos_right hm (show -(1/1000:ℝ) ≤ 0 by norm_num)
  unfold K
  linarith only [h,mul_le_mul_of_nonneg_left hc (m_pos f (show 0 < x by linarith)).le]

lemma g_exclude (hx : 0 < x) (hu : x ≤ 99/100) : A g x v₀ + 9/10*K a < 0 := by
  have hc : C g x false - floor v₀ g false ≤ -(1/1000) := by
    rw [sub_le_iff_le_add]
    simp only [C,u,floor,Bool.false_eq_true,if_false,one_mul]
    rw [div_le_iff₀ (by linarith : 0 < 1+x)]
    linarith
  have hm : 10^30 ≤ m g x / x^3 := by
    rw [le_div_iff₀ (by positivity : 0 < x^3)]
    have h := pow_le_pow_left₀ hx.le (by linarith : x ≤ 1+x) 3
    norm_num [m,u,κ]
    linarith
  unfold A
  have h := mul_le_mul_of_nonpos_right hm (show -(1/1000:ℝ) ≤ 0 by norm_num)
  unfold K
  linarith only [h,mul_le_mul_of_nonneg_left hc (div_pos (m_pos g hx) (pow_pos hx 3)).le]

end MarkovEquilibrium.Revision.Seven.Policy
