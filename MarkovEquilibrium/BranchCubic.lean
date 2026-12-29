import MarkovEquilibrium.BranchData

/-!
# Exactly three roots, all simple, for the continuation cubic

The endpoint signs are strict rational inequalities. Existence follows by the
intermediate value theorem over the reals. Exact division at three distinct
roots gives a complete factorization, excluding additional roots.

-/

noncomputable section
namespace MarkovEquilibrium.Branch
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem cubic_factor (a b c d : ℝ) (p : ℝ → ℝ)
    (form : ∀ y, p y = a+b*y+c*y^2+d*y^3)
    (l m h : ℝ) (lm : l < m) (mh : m < h)
    (lo : p l = 0) (mi : p m = 0) (hi : p h = 0) :
    ∀ y, p y = d * (y-l) * (y-m) * (y-h) := by
  let q := fun y => b + c*(l+y) + d*(l^2 + l*y + y^2)
  have fac : ∀ y, p y = (y-l)*q y := by
    intro y
    rw [form] at lo ⊢
    unfold q
    linear_combination lo
  have qm : q m = 0 := (mul_eq_zero.mp ((fac m).symm.trans mi)).resolve_left
    (sub_ne_zero.mpr (ne_of_gt lm))
  have qh : q h = 0 := (mul_eq_zero.mp ((fac h).symm.trans hi)).resolve_left
    (sub_ne_zero.mpr (ne_of_gt (lt_trans lm mh)))
  have fac2 : ∀ y, q y = (y-m)*(c + d*(l+m+y)) := by
    intro y
    unfold q at qm ⊢
    linear_combination qm
  have q3 : c+d*(l+m+h) = 0 :=
    (mul_eq_zero.mp ((fac2 h).symm.trans qh)).resolve_left
      (sub_ne_zero.mpr (ne_of_gt mh))
  intro y
  rw [fac, fac2]
  linear_combination (y-l)*(y-m)*q3

theorem P₀_continuous : Continuous P₀ := by
  unfold P₀ A C L R Nᵦ D
  fun_prop

def BoxL (y : ℝ) : Prop := (3803222857 / 50000000000) < y ∧ y < (1521289143 / 20000000000)

theorem rootL : ∃ y, BoxL y ∧ P₀ y = 0 := by
  have hl : P₀ (3803222857 / 50000000000) < 0 := by rw [P₀_expand]; norm_num
  have hu : 0 < P₀ (1521289143 / 20000000000) := by rw [P₀_expand]; norm_num
  obtain ⟨y, ⟨yl,yu⟩, h⟩ := intermediate_value_Icc
    (a := ((3803222857 / 50000000000) : ℝ)) (b := (1521289143 / 20000000000)) (by norm_num)
    P₀_continuous.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hl.le, hu.le⟩)
  refine ⟨y, ⟨yl.lt_of_ne ?_, yu.lt_of_ne ?_⟩, h⟩
  · intro he
    rw [← he] at h
    exact hl.ne h
  · intro he
    rw [he] at h
    exact hu.ne' h

def BoxM (y : ℝ) : Prop := (1123357441 / 100000000) < y ∧ y < (561678721 / 50000000)

theorem rootM : ∃ y, BoxM y ∧ P₀ y = 0 := by
  have hl : 0 < P₀ (1123357441 / 100000000) := by rw [P₀_expand]; norm_num
  have hu : P₀ (561678721 / 50000000) < 0 := by rw [P₀_expand]; norm_num
  obtain ⟨y, ⟨yl,yu⟩, h⟩ := intermediate_value_Icc'
    (a := ((1123357441 / 100000000) : ℝ)) (b := (561678721 / 50000000)) (by norm_num)
    P₀_continuous.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hu.le, hl.le⟩)
  refine ⟨y, ⟨yl.lt_of_ne ?_, yu.lt_of_ne ?_⟩, h⟩
  · intro he
    rw [← he] at h
    exact hl.ne' h
  · intro he
    rw [he] at h
    exact hu.ne h

def BoxH (y : ℝ) : Prop := (1336553347 / 100000000) < y ∧ y < (334138337 / 25000000)

theorem rootH : ∃ y, BoxH y ∧ P₀ y = 0 := by
  have hl : P₀ (1336553347 / 100000000) < 0 := by rw [P₀_expand]; norm_num
  have hu : 0 < P₀ (334138337 / 25000000) := by rw [P₀_expand]; norm_num
  obtain ⟨y, ⟨yl,yu⟩, h⟩ := intermediate_value_Icc
    (a := ((1336553347 / 100000000) : ℝ)) (b := (334138337 / 25000000)) (by norm_num)
    P₀_continuous.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hl.le, hu.le⟩)
  refine ⟨y, ⟨yl.lt_of_ne ?_, yu.lt_of_ne ?_⟩, h⟩
  · intro he
    rw [← he] at h
    exact hl.ne h
  · intro he
    rw [he] at h
    exact hu.ne' h

def lead : ℝ := (1180479791219831724967725375503954803 / 391818979050000000000000000000000000)

theorem lead_pos : 0 < lead := by unfold lead; positivity

theorem continuation_cubic :
    ∃ l m h, BoxL l ∧ BoxM m ∧ BoxH h ∧ l < m ∧ m < h ∧
      (∀ y, P₀ y = lead * (y-l) * (y-m) * (y-h)) ∧
      (∀ y, P₀ y = 0 ↔ y = l ∨ y = m ∨ y = h) := by
  obtain ⟨l, bl, pl⟩ := rootL
  obtain ⟨m, bm, pm⟩ := rootM
  obtain ⟨h, bh, ph⟩ := rootH
  have lm : l < m := lt_trans bl.2 (lt_trans (by norm_num) bm.1)
  have mh : m < h := lt_trans bm.2 (lt_trans (by norm_num) bh.1)
  have fac : ∀ y, P₀ y = lead * (y-l) * (y-m) * (y-h) :=
    cubic_factor _ _ _ _ P₀ P₀_expand l m h lm mh pl pm ph
  refine ⟨l, m, h, bl, bm, bh, lm, mh, fac, ?_⟩
  intro y
  rw [fac]
  simp [mul_eq_zero, sub_eq_zero, lead_pos.ne', or_assoc]

theorem continuation_simple (y : ℝ) (hy : P₀ y = 0) : deriv P₀ y ≠ 0 := by
  obtain ⟨l,m,h,_,_,_,lm,mh,fac,roots⟩ := continuation_cubic
  have ff : P₀ = fun x => lead * (x-l) * (x-m) * (x-h) := funext fac
  have df : HasDerivAt P₀ (lead * (y-m) * (y-h) + lead * (y-l) * (y-h) +
      lead * (y-l) * (y-m)) y := by
    rw [ff]
    convert ((((hasDerivAt_id' y).sub_const l).const_mul lead).mul
      ((hasDerivAt_id' y).sub_const m) |>.mul ((hasDerivAt_id' y).sub_const h)) using 1
    ring
  rw [df.deriv]
  have lh := lt_trans lm mh
  rcases (roots y).mp hy with rfl|rfl|rfl <;>
    simp [lead_pos.ne', sub_ne_zero.mpr lm.ne, sub_ne_zero.mpr lm.ne',
      sub_ne_zero.mpr mh.ne, sub_ne_zero.mpr mh.ne', sub_ne_zero.mpr lh.ne,
      sub_ne_zero.mpr lh.ne']

end MarkovEquilibrium.Branch
