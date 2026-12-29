import MarkovEquilibrium.Revision.SevenPeak

/-! The short-return equation separates into one-variable pieces.
Only one of these depends on the long-return ratio. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Game.Scalar
open Shock Set
set_option maxHeartbeats 4000000
variable {x y z r : ℝ}

def J (x : ℝ) := φ x + ρ*A d (min x ell)
def fee (z : ℝ) := δ * R z

lemma F_eq (z x y : ℝ) : F z x y = J x + G y + fee z := by
  unfold F J G fee
  ring

lemma Ad_slope (hx : x ∈ Icc lo ell) : -0.001 ≤ ρ*A' d x ∧ ρ*A' d x ≤ 0 := by
  have xp := pos_lo.trans_le hx.1
  have e := A'_eq d xp 0
  have l := pow_le_pow_left₀ pos_lo.le hx.1 4
  have u₂ := pow_le_pow_left₀ xp.le hx.2 2
  have h₂ := pow_le_pow_left₀ pos_lo.le hx.1 2
  have e' : ρ*A' d x * x^4 = ρ * (κ d * (1 + u d*x) *
      ((3 * floor 0 d false - 2) * u d * x + 3 * floor 0 d false)) := by
    rw [mul_assoc ρ,e]
  norm_num [κ,u,floor,ρ,α,P] at e'
  norm_num [ρ,α,P]
  unfold lo ell at hx
  unfold lo at l h₂
  unfold ell at u₂
  constructor <;> apply le_of_mul_le_mul_right _ (pow_pos xp 4) <;>
    linarith only [hx.1,hx.2,l,h₂,u₂,e']

lemma Ad_diff (hx : x ∈ Icc lo ell) (hy : y ∈ Icc lo ell) (xy : x ≤ y) :
    -0.001*(y-x) ≤ ρ*A d y - ρ*A d x ∧ ρ*A d y - ρ*A d x ≤ 0 := by
  have h (t) (ht : t ∈ Icc lo ell) :
      HasDerivAt (fun t => ρ*A d t) (ρ*A' d t) t :=
    (dA d (pos_lo.trans_le ht.1)).hasDerivAt.const_mul _
  exact ⟨above h (fun _ h => (Ad_slope h).1) hx hy xy,
    (below h (fun _ h => (Ad_slope h).2) hx hy xy).trans_eq (zero_mul _)⟩

lemma J_diff (hx : x ∈ Icc lo top) (hy : y ∈ Icc lo top) (xy : x ≤ y) :
    -0.016*(y-x) ≤ J y - J x ∧ J y - J x ≤ φ y - φ x := by
  have e := Ad_diff (trim (top_six hx)) (trim (top_six hy)) (min_le_min xy le_rfl)
  have tr : min y ell - min x ell ≤ y - x := by
    rcases le_total x ell with h|h
    · rw [min_eq_left h]; exact sub_le_sub (min_le_left _ _) le_rfl
    · rw [min_eq_right h,min_eq_right (h.trans xy)]; linarith
  unfold J
  constructor <;> linarith only [e.1,e.2,tr,phi_diff hx hy xy]

lemma J_down (hr : r ∈ Icc (109/100:ℝ) (111/100)) (pr : poly r = 0) :
    StrictAntiOn J (Icc lo r) := by
  intro x hx y hy lt
  have ht : r ≤ top := hr.2.trans (by norm_num [top])
  have sub := Icc_subset_Icc (le_refl lo) ht
  linarith only [(J_diff (sub hx) (sub hy) lt.le).2,phi_decr hr.1 pr hx hy lt]

lemma J_up (hr : 109/100 ≤ r) (pr : poly r = 0) :
    StrictMonoOn J (Icc r 6) := by
  intro x hx y hy lt
  have e : ell ≤ r := le_trans (by norm_num [ell]) hr
  rw [J,J,min_eq_right (e.trans hx.1),min_eq_right (e.trans hy.1)]
  exact add_lt_add_right (phi_incr hr pr hx hy lt) _

lemma J_bound (hx : x ∈ Icc lo top) : -1 ≤ J x ∧ J x ≤ 0 := by
  have lo0 : -0.2 ≤ J lo ∧ J lo ≤ 0 := by
    norm_num [J,φ,lo,ell,A,m,C,κ,u,floor,α,ρ,P,min_def]
  have hi0 : J top ≤ 0 := by
    norm_num [J,φ,top,ell,A,m,C,κ,u,floor,α,ρ,P,min_def]
  constructor
  · have h := (J_diff ⟨le_rfl,hx.1.trans hx.2⟩ hx hx.1).1
    have hb : x-lo ≤ 1 := by linarith only [hx.2,show top-lo ≤ 1 by norm_num [top,lo]]
    linarith only [h,hb,lo0.1]
  obtain ⟨t,ht,pt⟩ := poly_root
  rcases le_total x t with xt|xt
  · exact ((J_down ht pt).antitoneOn ⟨le_rfl,hx.1.trans xt⟩ ⟨hx.1,xt⟩ hx.1).trans lo0.2
  exact ((J_up ht.1 pt).monotoneOn ⟨xt,(top_six hx).2⟩
    ⟨xt.trans hx.2,by norm_num [top]⟩ hx.2).trans hi0

lemma fee_anti : StrictAntiOn fee (Icc 0.69 0.71) := by
  have h (t) (ht : t ∈ Icc (0.69:ℝ) 0.71) :
      HasDerivAt fee (δ * (0 + 9/10 * A' f t)) t := by
    have tp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.69) ht.1
    exact ((hasDerivAt_const t (A e (4/5))).add
      ((dA f tp).hasDerivAt.const_mul (9/10))).const_mul δ
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun _ ht => (h _ ht).continuousAt.continuousWithinAt
  intro t ht
  have tt := interior_subset ht
  have tp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.69) tt.1
  rw [(h t tt).deriv,zero_add]
  apply mul_neg_of_pos_of_neg (by norm_num [δ,P])
  apply mul_neg_of_pos_of_neg (by norm_num)
  apply lt_of_mul_lt_mul_right _ (pow_pos tp 4).le
  rw [A'_eq f tp,zero_mul]
  apply mul_neg_of_pos_of_neg (mul_pos (κ_pos _) (add_pos one_pos (mul_pos (u_pos _) tp)))
  norm_num [floor,u]
  linarith only [tt.1]

lemma fee_bound (hz : z ∈ Icc 0.69 0.71) : 0 < fee z ∧ fee z < 1/1000000000000000 := by
  have h : (0.69:ℝ) ≤ 0.71 := by norm_num
  constructor
  · refine lt_of_lt_of_le ?_ (fee_anti.antitoneOn hz ⟨h,le_rfl⟩ hz.2)
    norm_num [fee,δ,P,R,A,m,C,floor,u,κ]
  · refine lt_of_le_of_lt (fee_anti.antitoneOn ⟨le_rfl,h⟩ hz hz.1) ?_
    norm_num [fee,δ,P,R,A,m,C,floor,u,κ]

end MarkovEquilibrium.Revision.Seven.Game.Scalar
