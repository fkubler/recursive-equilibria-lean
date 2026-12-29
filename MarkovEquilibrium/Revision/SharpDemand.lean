import MarkovEquilibrium.Revision.SharpAtZero
/-! Appendix B.4, Step 6. The central binding floor and equation (87). -/
noncomputable section
open Set Real Classical
namespace MarkovEquilibrium.Revision.ThreeRoots.Setup
open Branch
set_option maxHeartbeats 1800000
variable {γ ι : ℝ} {q : Setup γ ι} {η : ℝ} {i : Bool} {x : Triple} {z : Plan}

lemma ratio_powers {p t : ℝ} (hp : 0 < p) (ht : 0 < t) (γ : ℝ) :
    p ^ γ = t ^ γ * (p/t)^γ := by
  rw [div_rpow hp.le ht.le,mul_div_cancel₀ _ (rpow_pos_of_pos ht _).ne']

namespace Solution
variable (s : q.Solution η 0 i x z)
include s

lemma adjusts (hη : 0 < η) (sm : q.Small η) :
    prev z 1 1 < z 1 1 ∧ q.wealth η 0 i x z 1 1 = 0 := by
  suffices prev z 1 1 < z 1 1 from ⟨this,s.zero this⟩
  apply lt_of_not_ge
  intro e
  have h₁ : z 1 1 = 1 := le_antisymm (e.trans s.firstB.2.le) (s.zp _ _)
  have h₂ := (s.lastB hη).2.trans h₁
  have hx : q.K/(1+q.d) ≤ x 1 := by
    rw [div_le_iff₀ (add_pos one_pos q.dp),mul_comm]
    have h : q.K*z 2 1 ≤ (1+q.d+2*0)*x 1 := s.price_lower hη.le le_rfl 2 1
    linarith only [h,mul_le_mul_of_nonneg_left (s.zp 2 1) q.kp.le]
  have high (t : I) : x t ^ γ * (η / x t) ≤ η*q.U^(γ-1) := by
    have hu := s.price_upper ⟨hη.le,sm.1⟩ ⟨le_rfl,zero_le_one⟩ t
    convert mul_le_mul_of_nonneg_left
      (rpow_le_rpow (s.xp t).le hu (show 0 ≤ γ-1 by linarith [q.risk])) hη.le using 1
    rw [rpow_sub_one (s.xp t).ne']; ring
  have low : (q.K/(1+q.d))^γ ≤ x 1 ^ γ :=
    rpow_le_rpow (div_pos q.kp (add_pos one_pos q.dp)).le hx q.risk_pos.le
  have hs := s.floor 1 1
  rw [s.w₁,s.w₂] at hs
  change 0 ≤ x 1 ^ γ * (η*z 1 1/x 1-1) + x 2 ^ γ * (η*z 1 2/x 2-0) at hs
  rw [h₁,h₂,mul_one] at hs
  linarith only [high 1,high 2,low,sm.2,hs]

lemma b_demand (hη : 0 < η) (sm : q.Small η) :
    q.cons η 0 i x z 1 1 = φ γ (x 1/x 2) ∧
    q.cons η 0 i x z 1 2 = ψ γ (x 1/x 2) := by
  let y := x 1/x 2
  have yp : 0 < y := div_pos (s.xp 1) (s.xp 2)
  have eq : q.cons η 0 i x z 1 2 = y*q.cons η 0 i x z 1 1 := by
    change η*z 1 2/x 2 = (x 1/x 2)*(η*z 1 1/x 1)
    rw [(s.lastB hη).2]
    field_simp [(s.xp _).ne']; ring
  have hs := (s.adjusts hη sm).2
  rw [s.w₁,s.w₂,eq,ratio_powers (s.xp 1) (s.xp 2)] at hs
  change x 2 ^ γ * y^γ * (q.cons η 0 i x z 1 1-1) +
    x 2 ^ γ * (y*q.cons η 0 i x z 1 1-0) = 0 at hs
  rw [← mul_power γ yp] at hs
  have h : q.cons η 0 i x z 1 1 = φ γ y := by
    rw [φ,eq_div_iff (add_pos one_pos (rpow_pos_of_pos yp _)).ne']
    apply mul_left_cancel₀ (mul_pos (rpow_pos_of_pos (s.xp 2) γ) yp).ne'
    linarith only [hs]
  exact ⟨h,eq.trans (congrArg (y*·) h)⟩

end Solution
end MarkovEquilibrium.Revision.ThreeRoots.Setup
