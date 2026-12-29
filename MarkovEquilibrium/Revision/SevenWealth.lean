import MarkovEquilibrium.Revision.SevenPolicy
import MarkovEquilibrium.Revision.SevenUpper
/-! State-dependent comparison and one-step restrictions. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Policy
open Shock Set Filter
variable (p : Policy) {s t : Shock} {x : ℝ}

lemma estimate (V : Shock → ℝ → ℝ) (b : ∃ B, ∀ s x, x ∈ p.reach s → V s x ≤ B)
    (recV : ∀ s x, x ∈ p.reach s → V s x ≤ cap s + 9/10 * ∑ t, P s t * V t (p.L t x)) :
    ∀ s x, x ∈ p.reach s → V s x ≤ K s := by
  let D := {i : Shock × ℝ | i.2 ∈ p.reach i.1}
  obtain ⟨B,hB⟩ := b
  have bd : ∃ b, ∀ i ∈ D, V i.1 i.2 - K i.1 ≤ b := by
    refine ⟨B,fun i hi => (sub_le_self _ ?_).trans (hB i.1 i.2 hi)⟩
    cases i.1 <;> norm_num [K]
  have h := discount D (fun i => V i.1 i.2 - K i.1) bd
  have imp (b : ℝ) (_hb : 0 ≤ b) (h : ∀ i ∈ D, V i.1 i.2 - K i.1 ≤ b) :
      ∀ i ∈ D, V i.1 i.2 - K i.1 ≤ 9/10*b := by
    rintro ⟨s,x⟩ hx
    have hs : ∑ t, P s t * V t (p.L t x) ≤ ∑ t, P s t * (K t + b) := by
      apply Finset.sum_le_sum
      intro t _
      have hh : 0 ≤ P s t := by cases s <;> cases t <;> norm_num [P]
      rcases hh.eq_or_lt with e|e
      · simp only [← e,zero_mul,le_refl]
      apply mul_le_mul_of_nonneg_left _ e.le
      have he : V t (p.L t x) - K t ≤ b := h (t,p.L t x) (p.step (s := s) hx e)
      linarith
    have row : ∑ t, P s t = 1 := by rw [sum_shock]; cases s <;> norm_num [P]
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,row,one_mul] at hs
    dsimp only
    linarith only [recV s x hx,hs,cap_mem s]
  exact fun s x hx => sub_nonpos.mp (h imp (s,x) hx)

lemma bound₁ (hx : x ∈ p.reach s) : p.Z₁ s x ≤ K s := by
  obtain ⟨B,hB⟩ := p.bound
  exact p.estimate p.Z₁ ⟨B,fun _ _ hx => (hB hx).1⟩
    (fun _ _ hx => (p.rec₁ hx).trans_le (add_le_add_right (A_cap _ (p.pos hx)) _)) s x hx

lemma bound₂ (hx : x ∈ p.reach s) : p.Z₂ s x ≤ K s := by
  obtain ⟨B,hB⟩ := p.bound
  exact p.estimate p.Z₂ ⟨B,fun _ _ hx => (hB hx).2⟩
    (fun _ _ hx => (p.rec₂ hx).trans_le (add_le_add_right (B_cap _ (p.pos hx)) _)) s x hx

lemma immediate (V : Shock → ℝ → ℝ) (nn : ∀ {s x}, x ∈ p.reach s → 0 ≤ V s x)
    (hx : x ∈ p.reach s) : 0 ≤ 9/10 * ∑ t, P s t * V t (p.L t x) := by
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro t _
  have h : 0 ≤ P s t := by cases s <;> cases t <;> norm_num [P]
  rcases h.eq_or_lt with e|e
  · rw [← e,zero_mul]
  exact mul_nonneg e.le (nn (p.step hx e))

lemma noRise (hx : x ∈ p.reach s) (h : 0 < P s t)
    (hm : x < p.L t x → 0 < A t (p.L t x) v₀) : p.L t x ≤ x := by
  apply le_of_not_gt
  intro e
  have hy := p.step hx h
  exact (p.up hx h e).not_gt ((add_pos_of_pos_of_nonneg (hm e)
    (p.immediate p.Z₁ p.nn₁ hy)).trans_eq (p.rec₁ hy).symm)

lemma noFall (hx : x ∈ p.reach s) (h : 0 < P s t)
    (hm : p.L t x < x → 0 < B t (p.L t x)) : x ≤ p.L t x := by
  apply le_of_not_gt
  intro e
  have hy := p.step hx h
  exact (p.down hx h e).not_gt ((add_pos_of_pos_of_nonneg (hm e)
    (p.immediate p.Z₂ p.nn₂ hy)).trans_eq (p.rec₂ hy).symm)

end MarkovEquilibrium.Revision.Seven.Policy
