import Mathlib

/-! The positive roots in the two-date example on page 7. -/
noncomputable section
namespace MarkovEquilibrium.Revision.TwoDates
open Set

/-- Two distinct zeros of the quadratic factor have the prescribed sum. -/
private theorem pair_sum {x y : ℝ} (h : x ≠ y)
    (hx : 109*(x^2+1)-100*Real.sqrt 10*x = 0)
    (hy : 109*(y^2+1)-100*Real.sqrt 10*y = 0) :
    109*(x+y)-100*Real.sqrt 10 = 0 := by
  apply (mul_eq_zero.mp (show (x-y)*(109*(x+y)-100*Real.sqrt 10) = 0 by
    linear_combination hx - hy)).resolve_left
  exact sub_ne_zero.mpr h

/-- The quadratic changes sign twice in the specified range. Its roots
and the positive zero of the other factor exhaust all positive solutions. -/
theorem roots : ∃ a b : ℝ, 39/100 < a ∧ a < 1 ∧ 1 < b ∧ b < 251/100 ∧
    ∀ t : ℝ, 0 < t →
      ((t^2-1)*(109*(t^2+1)-100*(Real.sqrt 10)*t) = 0 ↔ t = a ∨ t = 1 ∨ t = b) := by
  let q (t : ℝ) := 109*(t^2+1)-100*Real.sqrt 10*t
  have c : Continuous q := by unfold q; fun_prop
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)
  have lo : 3 < Real.sqrt 10 := by nlinarith [Real.sqrt_nonneg (10:ℝ)]
  have hi : Real.sqrt 10 < 3163/1000 := by nlinarith
  have l : 0 < q (39/100) := by unfold q; linarith
  have m : q 1 < 0 := by unfold q; linarith
  have r : 0 < q (251/100) := by unfold q; linarith
  obtain ⟨a,ha,za⟩ := intermediate_value_Icc' (show (39:ℝ)/100 ≤ 1 by norm_num)
    c.continuousOn (show 0 ∈ Icc (q 1) (q (39/100)) from ⟨m.le,l.le⟩)
  obtain ⟨b,hb,zb⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 251/100 by norm_num)
    c.continuousOn (show 0 ∈ Icc (q 1) (q (251/100)) from ⟨m.le,r.le⟩)
  have a₁ := lt_of_le_of_ne ha.2 (fun h => m.ne (by rw [← h,za]))
  have b₁ := lt_of_le_of_ne hb.1 (fun h => m.ne (by rw [h,zb]))
  refine ⟨a,b,lt_of_le_of_ne ha.1 (fun h => l.ne (by rw [h,za])),a₁,b₁,
    lt_of_le_of_ne hb.2 (fun h => r.ne (by rw [← h,zb])),?_⟩
  intro t ht
  change (t^2-1)*q t = 0 ↔ _
  rw [mul_eq_zero]
  constructor
  · rintro (h|h)
    · exact Or.inr (Or.inl (by nlinarith))
    by_cases e : t = a
    · exact Or.inl e
    exact Or.inr (Or.inr (by linarith [pair_sum e h za, pair_sum (a₁.trans b₁).ne za zb]))
  · rintro (rfl|rfl|rfl)
    · exact Or.inr za
    · exact Or.inl (by norm_num)
    · exact Or.inr zb

end MarkovEquilibrium.Revision.TwoDates
