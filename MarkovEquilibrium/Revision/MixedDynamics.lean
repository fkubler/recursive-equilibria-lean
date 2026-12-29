import MarkovEquilibrium.Revision.MixedData

/-! Rational secant identities replace an asymptotic implicit-function
argument. They also give uniqueness of the simultaneous zero in the
larger rectangle needed in part (b). -/

noncomputable section
namespace MarkovEquilibrium.Revision.Mixed
open Set Shock
set_option maxHeartbeats 2000000

def H (x : ℝ) := 77939/240000*x^2 - 3902101/6000000*x + 1920599/6000000
def L (x : ℝ) := -50469/5000000*x^2 + 4857331/5000000*x + 221829/1250000
def U (y : ℝ) := 27647351628489797/2654208000000*y^2 + 5529535615460209/26542080000000*y +
  1105911445410797/1061683200000000
def V (y : ℝ) := 1152637756319/110592000*y^2 + 1183250059631/5529600000*y +
  7091424598847/1105920000000

lemma F_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    F x y = (x-1) * (H x / x^3) + (y-19/20) * (U y / (50*y^3)) := by
  unfold F
  field_simp
  norm_num [R,A,e,κ,u,H,U]
  ring
lemma G_eq (x y : ℝ) : G x y = (x-1) * (4/5 * L x) - (y-19/20) * V y := by
  norm_num [G,S,B,e,κ,u,L,V]
  ring
lemma F_zero : F 1 (19/20) = 0 := by rw [F_eq (by norm_num) (by norm_num)]; ring
lemma G_zero : G 1 (19/20) = 0 := by rw [G_eq]; ring

lemma H_lb {x : ℝ} (hx : 94/100 ≤ x) : -(7/1000) ≤ H x / x^3 := by
  have hh : -(56/10000) ≤ H x := by
    unfold H
    linarith only [sq_nonneg (x - 3902101/3896950)]
  rw [le_div_iff₀ (pow_pos (by linarith) _)]
  have h := pow_le_pow_left₀ (by norm_num) hx 3
  linarith only [hh,h]
lemma H_neg {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 101/100) : H x / x^3 < 0 := by
  apply div_neg_of_neg_of_pos _ (pow_pos (by linarith) _)
  unfold H
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'), hx']
lemma L_bounds {x : ℝ} (hx : 94/100 ≤ x) (hx' : x ≤ 6) : 7/10 ≤ 4/5 * L x ∧ 4/5 * L x ≤ 6 := by
  unfold L
  constructor <;> linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'),
    hx,hx',sq_nonneg x]
lemma V_lb {y : ℝ} (hy : 94/100 ≤ y) : 9000 ≤ V y := by
  unfold V
  linarith only [hy,pow_le_pow_left₀ (by norm_num) hy 2]
lemma V_ub {y : ℝ} (hy : 94/100 ≤ y) (hy' : y ≤ 1) : V y ≤ 11000 := by
  unfold V
  linarith only [hy',pow_le_pow_left₀ (by linarith : 0 ≤ y) hy' 2]
lemma U_lb {y : ℝ} (hy : 94/100 ≤ y) (hy' : y ≤ 1) : 175 ≤ U y / (50 * y^3) := by
  have hy0 : 0 < y := by linarith
  rw [le_div_iff₀ (by positivity)]
  unfold U
  linarith only [hy,pow_le_pow_left₀ (by norm_num) hy 2,pow_le_pow_left₀ hy0.le hy' 3]

lemma G_right {x y : ℝ} (hx : 94/100 ≤ x) (hx' : x ≤ 6) (hy : 1 ≤ y) : G x y < 0 := by
  rw [G_eq]
  obtain ⟨hl,hu⟩ := L_bounds hx hx'
  have hv := V_lb (show 94/100 ≤ y by linarith)
  linarith only [mul_le_mul_of_nonneg_right (show x-1 ≤ 5 by linarith) (show 0 ≤ 4/5*L x by linarith),
    hu, mul_le_mul (show (1:ℝ)/20 ≤ y-19/20 by linarith) hv (by norm_num) (by linarith)]

/-- G nonnegative to the left of the fixed point forces F negative. -/
lemma below {x y : ℝ} (hx : 94/100 ≤ x) (hx' : x < 1) (hy : 94/100 ≤ y)
    (hg : 0 ≤ G x y) : F x y < 0 := by
  rw [G_eq] at hg
  have h1 := mul_le_mul_of_nonpos_left (L_bounds hx (by linarith)).1 (sub_nonpos.mpr hx'.le)
  have h2 : y - 19/20 ≤ 0 := by
    by_contra! h
    linarith only [hg, h1, hx', mul_pos h (show 0 < V y by linarith [V_lb hy])]
  have hy' : y ≤ 1 := by linarith
  have h3 := mul_le_mul_of_nonpos_left (V_ub hy hy') h2
  have h4 := mul_le_mul_of_nonpos_left (U_lb hy hy') h2
  have h5 := mul_le_mul_of_nonpos_left (H_lb hx) (sub_nonpos.mpr hx'.le)
  rw [F_eq (by linarith) (by linarith)]
  linarith only [h1,h3,h4,h5,hg,hx']

lemma above {x y : ℝ} (hx : 1 < x) (hx' : x ≤ 6)
    (hy : 94/100 ≤ y) (hy' : y ≤ 1) (hf : F x y ≤ 0) : 0 < G x y := by
  have hx0 : 94/100 ≤ x := by linarith
  rw [F_eq (by linarith) (by linarith)] at hf
  rw [G_eq]
  have h1 := mul_le_mul_of_nonneg_left (L_bounds hx0 hx').1 (sub_nonneg.mpr hx.le)
  rcases le_total y (19/20) with h | h
  · linarith only [h1, hx, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (show 0 ≤ V y by linarith [V_lb hy])]
  have h2 := mul_le_mul_of_nonneg_left (V_ub hy hy') (sub_nonneg.mpr h)
  have h3 := mul_le_mul_of_nonneg_left (U_lb hy hy') (sub_nonneg.mpr h)
  have h4 := mul_le_mul_of_nonneg_left (H_lb hx0) (sub_nonneg.mpr hx.le)
  linarith only [h1,h2,h3,h4,hf,hx]

lemma only_cycle {x y : ℝ} (hx : 94/100 ≤ x) (hx' : x ≤ 6) (hy : 94/100 ≤ y)
    (hf : F x y = 0) (hg : G x y = 0) : x = 1 ∧ y = 19/20 := by
  have hy' : y < 1 := lt_of_not_ge (fun h => (G_right hx hx' h).ne hg)
  rcases lt_trichotomy x 1 with h | h | h
  · exact ((below hx h hy hg.ge).ne hf).elim
  · refine ⟨h, ?_⟩
    rw [G_eq, h, sub_self, zero_mul, zero_sub, neg_eq_zero] at hg
    exact sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_right (show V y ≠ 0 by linarith [V_lb hy]))
  · exact ((above h hx' hy hy'.le hf.le).ne' hg).elim

lemma G_inj {x x' y : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 101/100)
    (h3 : 1 ≤ x') (h4 : x' ≤ 101/100) (he : G x y = G x' y) : x = x' := by
  have hu : x^2 + x*x' + x'^2 ≤ 12 := by
    linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ x) h2 2,
      pow_le_pow_left₀ (by linarith : 0 ≤ x') h4 2, sq_nonneg (x-x')]
  have hp : 0 < -50469/5000000*(x^2+x*x'+x'^2) + 24539/25000*(x+x') - 794003/1000000 := by
    linarith only [hu,h1,h3]
  rw [G_eq,G_eq] at he
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ hp.ne'
  rw [mul_zero]
  unfold L at he
  linear_combination 5/4 * he

lemma step {x : ℝ} (hx : 1 < x) (hx' : x ≤ 101/100) :
    ∃ y x', 19/20 < y ∧ y < 1 ∧ 1 < x' ∧ x' < x ∧ F x y = 0 ∧ G x' y = 0 := by
  have hfl : F x (19/20) < 0 := by
    rw [F_eq (by linarith) (by norm_num),sub_self,zero_mul,add_zero]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hx) (H_neg hx.le hx')
  have hfr : 0 < F x 1 := by
    rw [F_eq (by linarith) one_pos]
    linarith only [mul_le_mul_of_nonneg_left (H_lb (show 94/100 ≤ x by linarith))
      (sub_nonneg.mpr hx.le), hx', U_lb (y := 1) (by norm_num) le_rfl]
  have cf : ContinuousOn (F x) (Icc (19/20) 1) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    unfold F A
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  obtain ⟨y, ⟨hy, hy'⟩, hf⟩ := intermediate_value_Icc (by norm_num) cf
    (show (0:ℝ) ∈ Icc _ _ from ⟨hfl.le,hfr.le⟩)
  have h1 : 19/20 < y := hy.lt_of_ne (by rintro rfl; exact hfl.ne hf)
  have h2 : y < 1 := hy'.lt_of_ne (by rintro rfl; exact hfr.ne' hf)
  have h3 : G 1 y < 0 := by
    rw [G_eq,sub_self,zero_mul,zero_sub]
    exact neg_neg_of_pos (mul_pos (sub_pos.mpr h1) (by linarith [V_lb (show 94/100 ≤ y by linarith)]))
  have h4 := above hx (by linarith) (by linarith : 94/100 ≤ y) hy' hf.le
  have cg : Continuous (fun t => G t y) := by unfold G S B; fun_prop
  obtain ⟨x', ⟨hx1,hx2⟩,hg⟩ := intermediate_value_Icc hx.le cg.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨h3.le,h4.le⟩)
  exact ⟨y,x',h1,h2,hx1.lt_of_ne (by rintro rfl; exact h3.ne hg),
    hx2.lt_of_ne (by rintro rfl; exact h4.ne' hg),hf,hg⟩

end MarkovEquilibrium.Revision.Mixed
