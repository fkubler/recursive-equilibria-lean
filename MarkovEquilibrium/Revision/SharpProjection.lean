import MarkovEquilibrium.Revision.SharpDemand
/-! Appendix B.4, Step 7. Projecting a zero-ε solution onto the reduced
equations with only the relative price and two adjustments. -/
noncomputable section
open Set Real Classical
namespace MarkovEquilibrium.Revision.ThreeRoots.Setup
open Branch
set_option maxHeartbeats 2400000
variable {γ ι : ℝ} {q : Setup γ ι} {η : ℝ} {i : Bool} {x : Triple} {z : Plan}

lemma φ_gap {y : ℝ} (hy : 0 < y) (γ : ℝ) :
    y^γ * (1-φ γ y) = ψ γ y := by
  unfold ψ φ
  rw [← mul_power γ hy]
  have h := (add_pos one_pos (rpow_pos_of_pos hy (γ-1))).ne'
  field_simp

namespace Solution
variable (s : q.Solution η 0 i x z)
include s

lemma clear_n (hη : 0 < η) (sm : q.Small η) :
    q.cons η 0 i x z 2 1 = 1 + q.d - φ γ (x 1 / x 2) := by
  have h := s.clear 1
  rw [Fin.sum_univ_three,(s.b_demand hη sm).1] at h
  rw [show q.cons η 0 i x z 0 1 = 0 by change 0*z 0 1/x 1 = 0; ring] at h
  change 0 + _ + _ = 1+q.d+2*0 at h
  linarith

lemma clear_t (hη : 0 < η) (sm : q.Small η) :
    q.cons η 0 i x z 0 2 = q.Ω - ψ γ (x 1/x 2) - (1-q.θ)*q.Ω*z 2 2/x 2 := by
  have h := s.clear 2
  rw [Fin.sum_univ_three,(s.b_demand hη sm).2] at h
  change _ + _ + (1-q.θ)*q.Ω*z 2 2/x 2 = q.Ω+2*0 at h
  linarith

lemma equations (hη : 0 < η) (sm : q.Small η) :
    let y := x 1/x 2
    let M := q.θ*z 0 2 + (1-q.θ)*z 2 2
    ψ γ y < q.Ω ∧ x 2 = 1/(1-q.t*ψ γ y)*M ∧
      F γ q.d q.t y = q.K*z 2 2/M := by
  let y := x 1/x 2
  let M := q.θ*z 0 2 + (1-q.θ)*z 2 2
  have hm : 0 < M := add_pos (mul_pos q.θp (zero_lt_one.trans_le (s.zp _ _)))
    (mul_pos q.theta (zero_lt_one.trans_le (s.zp _ _)))
  have h₂ : x 2 * (q.Ω - ψ γ y) = q.Ω*M := by
    have h : q.θ*q.Ω*z 0 2/x 2 = q.Ω - ψ γ y - (1-q.θ)*q.Ω*z 2 2/x 2 :=
      s.clear_t hη sm
    have hh := (s.xp 2).ne'
    field_simp at h
    unfold M
    linarith only [h]
  have hp := pos_of_mul_pos_right (h₂.symm ▸ (mul_pos q.pos hm) :
    0 < x 2 * (q.Ω - ψ γ y)) (s.xp 2).le
  have et : x 2 * (1-q.t*ψ γ y) = M := by
    apply mul_left_cancel₀ q.pos.ne'
    have ht : q.Ω*q.t = 1 := one_div_mul_cancel q.tp.ne'
    linear_combination h₂ - x 2 * ψ γ y * ht
  have ht := pos_of_mul_pos_right (hm.trans_eq et.symm) (s.xp _).le
  refine ⟨sub_pos.mp hp,?_,?_⟩
  · rw [div_mul_eq_mul_div,one_mul,eq_div_iff ht.ne']
    exact et
  · have h₁ : q.K*z 2 2/x 1 = 1+q.d-φ γ y := by
      rw [s.lastC.2]
      exact s.clear_n hη sm
    have en := (div_eq_iff (s.xp 1).ne').mp h₁
    change y * (1+q.d-φ γ y) / (1-q.t * ψ γ y) = q.K*z 2 2/M
    rw [div_eq_div_iff ht.ne' hm.ne',← et,en]
    have hy : y*x 2 = x 1 := div_mul_cancel₀ _ (s.xp 2).ne'
    linear_combination (1+q.d-φ γ y)*(1-q.t*ψ γ y)*hy

lemma wa_eq (hη : 0 < η) (sm : q.Small η) :
    q.wealth η 0 i x z 0 1 = q.wa (x 2) (x 1/x 2) (z 2 2) := by
  rw [s.equalA,s.w₂,s.clear_t hη sm]
  rfl
lemma wc_eq (hη : 0 < η) (sm : q.Small η) :
    q.wealth η 0 i x z 2 1 = q.wc (x 2) (x 1/x 2) (z 2 2) := by
  let y := x 1 / x 2
  rw [s.w₁,s.w₂,s.clear_n hη sm,ratio_powers (s.xp 1) (s.xp 2)]
  change x 2 ^ γ * y^γ * (1+q.d-φ γ y-0) +
    x 2 ^ γ * ((1-q.θ)*q.Ω*z 2 2/x 2-0) = _
  unfold wc
  rw [rpow_sub_one (s.xp 2).ne']
  have eq := φ_gap (div_pos (s.xp 1) (s.xp 2)) γ
  unfold y
  rw [← eq]
  ring

end Solution
end MarkovEquilibrium.Revision.ThreeRoots.Setup
