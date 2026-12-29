import MarkovEquilibrium.Revision.SharpBounds
/-! Appendix B.4, Step 6. The initial shortfalls and the two passive households. -/
noncomputable section
open Set Real Classical
namespace MarkovEquilibrium.Revision.ThreeRoots.Setup
open Branch
set_option maxHeartbeats 2000000
variable {γ ι : ℝ} {q : Setup γ ι} {η : ℝ} {i : Bool} {x : Triple} {z : Plan}
namespace Solution
variable (s : q.Solution η 0 i x z)
include s

lemma passive {h t : I} (he : q.e 0 i h t = 0) (hr : 0 < q.R η 0 i h t) :
    0 < q.wealth η 0 i x z h t ∧ z h t = prev z h t := by
  have hp : 0 < x t ^ γ * (q.cons η 0 i x z h t - q.e 0 i h t) := by
    rw [he,sub_zero]
    exact mul_pos (rpow_pos_of_pos (s.xp t) _)
      (div_pos (mul_pos hr (zero_lt_one.trans_le (s.zp h t))) (s.xp t))
  have hw : 0 < q.wealth η 0 i x z h t := by
    fin_cases t
    · change 0 < q.wealth η 0 i x z h 0; rw [s.w₀]; exact add_pos_of_pos_of_nonneg hp (s.floor _ _)
    · change 0 < q.wealth η 0 i x z h 1; rw [s.w₁]; exact add_pos_of_pos_of_nonneg hp (s.floor _ _)
    · change 0 < q.wealth η 0 i x z h 2; rw [s.w₂]; exact hp
  exact ⟨hw,s.stays hw⟩

lemma firstB : 0 < q.wealth η 0 i x z 1 0 ∧ z 1 0 = 1 :=
  s.passive rfl (q.J_pos i)
lemma nextC : 0 < q.wealth η 0 i x z 2 1 ∧ z 2 1 = z 2 0 :=
  s.passive rfl q.kp
lemma lastC : 0 < q.wealth η 0 i x z 2 2 ∧ z 2 2 = z 2 1 :=
  s.passive rfl (mul_pos q.theta q.pos)
lemma lastB (hη : 0 < η) : 0 < q.wealth η 0 i x z 1 2 ∧ z 1 2 = z 1 1 :=
  s.passive rfl hη

lemma equalA : q.wealth η 0 i x z 0 1 = q.wealth η 0 i x z 0 2 := by
  rw [s.w₁]
  change x 1 ^ γ * (0 * z 0 1 / x 1 - 0) + _ = _
  ring

lemma startA (h : i = true) : 0 < q.wealth η 0 i x z 0 0 ∧ z 0 0 = 1 := by
  subst i
  exact s.passive rfl (q.J_pos true)
lemma startC (h : i = false) : 0 < q.wealth η 0 i x z 2 0 ∧ z 2 0 = 1 := by
  subst i
  exact s.passive rfl (q.J_pos false)

lemma clearing (t : I) : q.R η 0 i 0 t * z 0 t + q.R η 0 i 1 t * z 1 t +
    q.R η 0 i 2 t * z 2 t = q.resources 0 i t * x t := by
  have h := s.clear t
  rw [Fin.sum_univ_three] at h
  simp only [cons,← add_div] at h
  exact (div_eq_iff (s.xp t).ne').mp h

lemma shortfall : x 0 ^ γ = q.short i := by
  have h := s.clearing 0
  rw [s.firstB.2] at h
  have hu : (1+q.d)*x 0 = 2*q.J i := by
    cases i
    · rw [(s.startC rfl).2] at h
      change 0 * z 0 0 + q.J false * 1 + q.J false * 1 = (1+q.d+2*0)*x 0 at h
      linarith
    · rw [(s.startA rfl).2] at h
      change q.J true * 1 + q.J true * 1 + 0*z 2 0 = (1+q.d+2*0)*x 0 at h
      linarith
  have hx : x 0 = (q.short i)^(1/γ) := by
    apply mul_left_cancel₀ (add_pos one_pos q.dp).ne'
    unfold J at hu
    linarith
  rw [hx,recovered γ q.risk_pos (q.short_pos i)]

lemma first_short (h : i = true) :
    q.wealth η 0 i x z 2 0 = q.wealth η 0 i x z 2 1 - q.S₁ := by
  rw [s.w₀,s.shortfall]
  subst i
  change q.S₁ * (0 * z 2 0 / x 0 - 1) + _ = _
  ring

lemma second_short (h : i = false) :
    q.wealth η 0 i x z 0 0 = q.wealth η 0 i x z 0 1 - q.S₂ := by
  rw [s.w₀,s.shortfall]
  subst i
  change q.S₂ * (0 * z 0 0 / x 0 - 1) + _ = _
  ring

end Solution
end MarkovEquilibrium.Revision.ThreeRoots.Setup
