import MarkovEquilibrium.Revision.SharpProjection
import MarkovEquilibrium.Revision.SharpSelection
/-! Appendix B.4, Steps 6–7. All limiting solutions obey the reduced
system. When that system selects the two roots, strictness follows. -/
noncomputable section
open Set Real Classical
namespace MarkovEquilibrium.Revision.ThreeRoots.Setup.Solution
open Branch
set_option maxHeartbeats 2400000
variable {γ ι : ℝ} {q : Setup γ ι} {η : ℝ} {i : Bool} {x : Triple} {z : Plan}
variable (s : q.Solution η 0 i x z)
include s

lemma passiveA (h : 0 < q.wealth η 0 i x z 0 1) : z 0 2 = z 0 0 :=
  (s.stays (h.trans_eq s.equalA)).trans (s.stays h)

theorem reduced (hη : 0 < η) (sm : q.Small η) :
    Reduced q i (x 2) (x 1/x 2) (z 0 2) (z 2 2) := by
  obtain ⟨h,e,f⟩ := s.equations hη sm
  have wc := s.wc_eq hη sm
  have wa := s.wa_eq hη sm
  have hc := s.lastC.2.trans s.nextC.2
  refine ⟨s.xp 2,div_pos (s.xp 1) (s.xp 2),s.zp 0 2,s.zp 2 2,h,e,f,?_,?_,?_,?_,?_,?_⟩
  · intro ht
    linarith only [s.first_short ht,s.floor 2 0,wc]
  · intro ht
    linarith only [s.second_short ht,s.floor 0 0,wa]
  · intro ht lt
    have hw := s.zero (h := 2) (t := 0) (lt.trans_eq hc)
    linarith only [s.first_short ht,wc,hw]
  · intro ht lt
    rw [← wa]
    refine le_antisymm (le_of_not_gt ?_) (s.floor _ _)
    intro h
    exact lt.ne' ((s.passiveA h).trans (s.startA ht).2)
  · intro ht
    exact hc.trans (s.startC ht).2
  · intro ht lt
    have h : 0 < q.wealth η 0 i x z 0 1 := by
      linarith only [s.second_short ht,s.floor 0 0,q.p₂]
    have hw := s.zero (h := 0) (t := 0) (lt.trans_eq (s.passiveA h))
    linarith only [s.second_short ht,hw,wa]

theorem strict (a : Selection q) (hη : 0 < η) (sm : q.Small η) :
    x 1/x 2 = a.y i ∧ prev z 1 1 < z 1 1 ∧
      ∀ h t, (h,t) ≠ ((1:I),(1:I)) → 0 < q.wealth η 0 i x z h t := by
  have r := s.reduced hη sm
  obtain ⟨hy,ha,hc,h₁,h₂⟩ := a.chosen r
  have hx := r.eq92
  rw [ha,hc,mul_one,mul_one,add_sub_cancel,mul_one] at hx
  have A₂ : 0 < q.wealth η 0 i x z 0 2 := by
    rw [s.w₂]
    apply mul_pos (rpow_pos_of_pos (s.xp _) _)
    change 0 < q.θ*q.Ω*z 0 2/x 2 - q.θ*(q.Ω-q.D)
    rw [ha,mul_one,hx,one_div,div_inv_eq_mul]
    have hsl := a.sl i
    rw [← hy] at hsl
    have hω : q.Ω*q.t = 1 := one_div_mul_cancel q.tp.ne'
    convert mul_pos q.θp (sub_pos.mpr hsl) using 1
    linear_combination -q.θ*ψ γ (x 1/x 2)*hω
  have A₀ : 0 < q.wealth η 0 i x z 0 0 := by
    rcases Bool.eq_false_or_eq_true i with hi|hi
    · exact (s.startA hi).1
    rw [s.second_short hi,s.wa_eq hη sm]; exact sub_pos.mpr (h₂ hi)
  have C₀ : 0 < q.wealth η 0 i x z 2 0 := by
    rcases Bool.eq_false_or_eq_true i with hi|hi
    · rw [s.first_short hi,s.wc_eq hη sm]; exact sub_pos.mpr (h₁ hi)
    exact (s.startC hi).1
  refine ⟨hy,(s.adjusts hη sm).1,?_⟩
  intro h t he
  fin_cases h <;> fin_cases t
  · exact A₀
  · exact A₂.trans_eq s.equalA.symm
  · exact A₂
  · exact s.firstB.1
  · exact (he rfl).elim
  · exact (s.lastB hη).1
  · exact C₀
  · exact s.nextC.1
  · exact s.lastC.1
end MarkovEquilibrium.Revision.ThreeRoots.Setup.Solution
