import MarkovEquilibrium.Revision.SevenGame
import MarkovEquilibrium.Revision.SevenDeriv

/-! Exact short-return estimates for the rational calibration.
Multiplication by x⁴ reduces the first household's marginal surplus
to a quadratic. The second household's derivative is already quadratic. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Game.Scalar
open Shock Set
set_option maxHeartbeats 3200000

lemma pos_lo : 0 < lo := by norm_num [lo]
lemma lo_ell : lo < ell := by norm_num [lo,ell]
lemma ell_six : ell < 6 := by norm_num [ell]
lemma rho_pos : 0 < ρ := by norm_num [ρ,α,P]

lemma A'_eq (s : Shock) {x : ℝ} (hx : 0 < x) (v : ℝ) :
    A' s x v * x^4 = κ s * (1 + u s * x) *
      ((3 * floor v s false - 2) * u s * x + 3 * floor v s false) := by
  have h := (add_pos one_pos (mul_pos (u_pos s) hx)).ne'
  simp only [A',m',m,C,Bool.false_eq_true,if_false]
  field_simp
  ring

lemma B'_eq (s : Shock) {x : ℝ} (hx : 0 < x) :
    B' s x = κ s * u s * (1 + u s * x) * (2 - 3 * floor 0 s true * (1 + u s * x)) := by
  have h := (add_pos one_pos (mul_pos (u_pos s) hx)).ne'
  simp only [B',m',m,C,if_true]
  field_simp
  ring

/-- σ in the implementation includes the factor 1/(1-q). -/
lemma sigma_slope {x : ℝ} (hx : x ∈ Icc lo 6) : 83/100 < 3/4 * σ' x := by
  have xp := pos_lo.trans_le hx.1
  rw [σ',B'_eq _ xp,B'_eq _ xp]
  have sq : x^2 ≤ 36 := by nlinarith only [hx.2,xp]
  norm_num [κ,u,floor,α,P]
  unfold lo at hx
  linarith only [hx.1,sq]

lemma sigma_mono : StrictMonoOn σ (Icc lo 6) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun x hx => (dσ (pos_lo.trans_le hx.1)).continuousAt.continuousWithinAt
  intro x h
  have hx := interior_subset h
  rw [(dσ (pos_lo.trans_le hx.1)).hasDerivAt.deriv]
  linarith only [sigma_slope hx]

lemma sigma_le {x : ℝ} (hx : x ∈ Icc lo 6) : 3/4 * σ x ≤ 36.21 := by
  refine (mul_le_mul_of_nonneg_left (sigma_mono.monotoneOn hx
    ⟨hx.1.trans hx.2,le_rfl⟩ hx.2) (by norm_num : (0:ℝ) ≤ 3/4)).trans ?_
  norm_num [σ,B,m,C,κ,u,floor,P,α]

lemma Bd_le {x : ℝ} (hx : x ∈ Icc lo 6) : B d x ≤ 0.01 := by
  have xp := pos_lo.trans_le hx.1
  have h1 : C d x true ≤ 1 := by
    simp only [C,u,if_true,one_mul]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h2 : m d x ≤ 0.01 := by
    have he := pow_le_pow_left₀ (add_pos one_pos xp).le
      (show 1+x ≤ 7 by linarith only [hx.2]) 3
    norm_num [m,κ,u]
    linarith only [he]
  exact (mul_le_of_le_one_right (m_pos d xp).le ((sub_le_self _
    (by norm_num [floor] : 0 ≤ floor 0 d true)).trans h1)).trans h2

lemma H_slope {x : ℝ} (hx : x ∈ Icc lo 6) :
    7000000000 < -(5/6) * B' b x := by
  have xp := pos_lo.trans_le hx.1
  rw [B'_eq _ xp]
  unfold lo at hx
  have sq := sq_nonneg (x - 0.92)
  norm_num [κ,u,floor]
  linarith only [hx.1,sq]

lemma H_mono : StrictMonoOn H (Icc lo 6) := by
  have h (x) (hx : x ∈ Icc lo 6) : HasDerivAt H (-(5/6) * B' b x) x :=
    (dB b (pos_lo.trans_le hx.1)).hasDerivAt.const_mul _
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun x hx => (h x hx).continuousAt.continuousWithinAt
  intro x hx
  rw [(h _ (interior_subset hx)).deriv]
  exact lt_trans (by norm_num) (H_slope (interior_subset hx))

lemma H_ell : 40 < H ell := by norm_num [H,B,m,C,κ,u,floor,ell]

end MarkovEquilibrium.Revision.Seven.Game.Scalar
