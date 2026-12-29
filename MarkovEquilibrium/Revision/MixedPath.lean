import MarkovEquilibrium.Revision.MixedTree

/-! Commodity prices, absolute multipliers and the monetary wealth recursion
for any path obeying the two alternating wealth equations. -/

noncomputable section
namespace MarkovEquilibrium.Revision.Mixed
open Model TreeProbability Shock Node
set_option maxHeartbeats 1500000

structure Run where
  x : ℕ → ℝ
  y : ℕ → ℝ
  xb : ∀ n, 1 ≤ x n ∧ x n ≤ 101/100
  yb : ∀ n, 19/20 ≤ y n ∧ y n < 1
  f : ∀ n, F (x n) (y n) = 0
  g : ∀ n, G (x (n+1)) (y n) = 0
  repeat_y : ∀ n k, x n = x k → y n = y k

namespace Run
variable (r : Run)

lemma xp (n : ℕ) : 0 < r.x n := one_pos.trans_le (r.xb n).1
lemma yp (n : ℕ) : 0 < r.y n := lt_of_lt_of_le (by norm_num) (r.yb n).1

def ratio : Node → ℝ
  | visit n | exit n _ => r.x n
  | back n => r.y n

def scale : ℕ → ℝ
  | 0 => 1
  | n+1 => scale n * (r.x n)^3 / (r.y n)^3

lemma scale_pos (n : ℕ) : 0 < r.scale n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => exact div_pos (mul_pos ih (pow_pos (r.xp n) _)) (pow_pos (r.yp n) _)

def l : Node → ℝ
  | visit n | exit n _ => r.scale n
  | back n => r.scale (n+1)

def factor (i : Bool) (v : Node) := r.l v * (if i then 1 else r.ratio v ^ 3)
def p (v : Node) := discountProbability E T v * r.l v * m (state v) (r.ratio v)
def plan : AllocationPrices Bool Node := ⟨r.p,fun i v => C (state v) (r.ratio v) i⟩

def raw : Bool → Node → ℝ
  | false, visit _ => 0
  | true, visit n => S (r.x n)
  | false, back n => A b (r.y n)
  | true, back _ => 0
  | false, exit n _ => 5 * A c (r.x n)
  | true, exit n _ => 5 * B c (r.x n)

def W (i : Bool) (v : Node) := discountProbability E T v * r.l v * r.raw i v

lemma rp (v : Node) : 0 < r.ratio v := by
  cases v with
  | visit n | exit n _ => exact r.xp n
  | back n => exact r.yp n
lemma lp (v : Node) : 0 < r.l v := by
  cases v <;> exact r.scale_pos _
lemma pp (v : Node) : 0 < r.p v :=
  mul_pos (mul_pos (discountProbability_pos E T v) (r.lp v)) (m_pos _ (r.rp v))
lemma cp (i : Bool) (v : Node) : 0 < r.plan.consumption i v := C_pos _ (r.rp v) i
lemma fp (i : Bool) (v : Node) : 0 < r.factor i v := by
  apply mul_pos (r.lp v)
  split
  · exact one_pos
  exact pow_pos (r.rp v) _
lemma clear (v : Node) : (∑ i, r.plan.consumption i v) = E.resources (T.shock v) :=
  (C_sum (state v) (r.rp v)).trans (resources _).symm

lemma q (v : Node) (i : Bool) : nodeQ E T r.plan v i = (r.factor i v)⁻¹ := by
  change discountProbability E T v * E.taste i (state v) *
    (C (state v) (r.ratio v) i) ^ (-E.gamma i) / r.p v = _
  rw [mul_assoc, static _ (r.rp v), p, factor]
  have h := (m_pos (state v) (r.rp v)).ne'
  have h' := (discountProbability_pos E T v).ne'
  have h'' := (r.lp v).ne'
  have h''' := (r.rp v).ne'
  cases i <;> simp only [if_true, if_false, Bool.false_eq_true] <;> field_simp <;> ring

lemma scale_eq (n : ℕ) : r.scale (n+1) * r.y n ^ 3 = r.scale n * r.x n ^ 3 := by
  rw [scale, div_mul_cancel₀ _ (pow_pos (r.yp n) 3).ne']

lemma factor_step (i : Bool) (v : Node) :
    r.factor i (prev v) = r.factor i v ∨
    (r.factor i (prev v) ≤ r.factor i v ∧ r.W i v = 0) := by
  cases v with
  | visit n =>
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      cases i
      · right
        refine ⟨?_, by simp [W,raw]⟩
        change r.scale (n+1) * r.y n ^ 3 ≤ r.scale (n+1) * r.x (n+1) ^ 3
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (r.yp _).le
          ((r.yb _).2.le.trans (r.xb _).1) _) (r.scale_pos _).le
      · exact Or.inl rfl
  | back n =>
    cases i
    · exact Or.inl (r.scale_eq n).symm
    · right
      refine ⟨?_, by simp [W,raw]⟩
      change r.scale n * 1 ≤ r.scale (n+1) * 1
      rw [mul_one, mul_one, scale, le_div_iff₀ (pow_pos (r.yp n) _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (r.yp _).le
        ((r.yb _).2.le.trans (r.xb _).1) _) (r.scale_pos _).le
  | exit n k => cases k <;> exact Or.inl rfl

lemma raw_nn (i : Bool) (v : Node) : 0 ≤ r.raw i v := by
  cases v with
  | visit n =>
    have hx := r.xb n
    cases i
    · exact le_rfl
    · unfold raw S
      exact add_nonneg (B_a_pos (by linarith [hx.1]) (by linarith [hx.2])).le
        (mul_nonneg (by norm_num) (B_c_pos (by linarith [hx.1]) (by linarith [hx.2])).le)
  | back n =>
    cases i
    · exact (A_b_pos (r.yb n).1).le
    exact le_rfl
  | exit n k =>
    have hx := r.xb n
    cases i
    · exact mul_nonneg (by norm_num) (A_c_pos (by linarith [hx.1])).le
    exact mul_nonneg (by norm_num) (B_c_pos (by linarith [hx.1]) (by linarith [hx.2])).le

lemma W_nn (i : Bool) (v : Node) : 0 ≤ r.W i v :=
  mul_nonneg (mul_pos (discountProbability_pos E T v) (r.lp v)).le (r.raw_nn i v)

lemma f_scaled (n : ℕ) :
    r.scale n * R (r.x n) + r.scale (n+1) * A b (r.y n) / 50 = 0 := by
  have h := r.f n
  unfold F at h
  rw [scale]
  have hx := (r.xp n).ne'
  have hy := (r.yp n).ne'
  field_simp at h ⊢
  linear_combination r.scale n * h

lemma balance (i : Bool) (v : Node) :
    r.W i v = r.p v * (r.plan.consumption i v - E.floor i (T.shock v)) +
      ∑ j ∈ T.children v, r.W i j := by
  change r.W i v = r.p v * (C (state v) (r.ratio v) i - e (state v) i) +
    ∑ j ∈ kids v, r.W i j
  rw [p, mul_assoc (discountProbability E T v * r.l v)]
  cases i
  · rw [← A_eq _ (r.rp v)]
    cases v with
    | visit n =>
      simp only [W, raw, kids, Finset.sum_insert, Finset.mem_singleton, reduceCtorEq, not_false_eq_true,
        Finset.sum_singleton, disc_back, disc_exit, l, state, ratio]
      have h := r.f_scaled n
      unfold R at h
      linear_combination -discountProbability E T (visit n) * h
    | back n =>
      simp [W,kids,raw,state,l,ratio]
    | exit n k =>
      simp only [W,kids,raw,state,l,ratio,Finset.sum_singleton,disc_tail]
      ring
  · rw [← B_eq _ (r.rp v)]
    cases v with
    | visit n =>
      simp only [W,raw,kids,Finset.sum_insert,Finset.mem_singleton,reduceCtorEq,not_false_eq_true,
        Finset.sum_singleton,disc_exit,l,state,ratio,S]
      ring
    | back n =>
      simp only [W,raw,kids,Finset.sum_singleton,disc_visit,l,state,ratio]
      have h := r.g n
      unfold G at h
      linear_combination -discountProbability E T (back n) * r.scale (n+1) * h
    | exit n k =>
      simp only [W,kids,raw,state,l,ratio,Finset.sum_singleton,disc_tail]
      ring

end Run
end MarkovEquilibrium.Revision.Mixed
