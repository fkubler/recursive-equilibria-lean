import MarkovEquilibrium.Revision.SevenTable

noncomputable section
namespace MarkovEquilibrium.Revision.Seven
open Model TreeProbability Shock Label TwoPV Classical
set_option maxHeartbeats 2000000

def memory : List Shock → Label
  | [] => lo
  | s :: l => step (memory l) s

namespace Run
variable (r : Run)
abbrev E := economy r.v r.feasible
abbrev Node := CanonicalTree.History r.E a
abbrev T := CanonicalTree.histories r.E a
def label (v : r.Node) := memory v.val
lemma state (v : r.Node) : st (r.label v) = r.T.shock v := by
  rcases v with ⟨_|⟨s,l⟩,h⟩
  · rfl
  exact st_step _ _
lemma transition (v : r.Node) :
    r.label v = step (r.label (r.T.parent v)) (r.T.shock v) := by
  rcases v with ⟨_|⟨s,l⟩,h⟩ <;> rfl
lemma possible (v : r.Node) : 0 < P (st (r.label (r.T.parent v))) (r.T.shock v) := by
  rw [r.state]
  by_cases hv : v = r.T.root
  · subst v
    change 0 < P a a
    norm_num [P]
  exact child_transition_pos r.E r.T ((r.T.child_iff _ _).mpr ⟨hv,rfl⟩)

def ratio (v : r.Node) := r.t (r.label v)
lemma rp (v : r.Node) : 0 < r.ratio v := r.tp _
def l (v : r.Node) : ℝ :=
  if h : v = r.T.root then 1 else
    if r.ratio (r.T.parent v) ≤ r.ratio v then l (r.T.parent v)
    else l (r.T.parent v) * (r.ratio (r.T.parent v))^3 / (r.ratio v)^3
termination_by r.T.depth v
decreasing_by all_goals have := r.T.depth_parent v h; omega

lemma lp (v : r.Node) : 0 < r.l v := by
  rw [l]
  split_ifs with h
  · exact one_pos
  · exact lp (r.T.parent v)
  · exact div_pos (mul_pos (lp (r.T.parent v)) (pow_pos (r.rp _) _)) (pow_pos (r.rp _) _)
termination_by r.T.depth v
decreasing_by all_goals have := r.T.depth_parent v h; omega

def factor (i : Bool) (v : r.Node) := r.l v * (if i then 1 else r.ratio v ^ 3)
def p (v : r.Node) := discountProbability r.E r.T v * r.l v * m (r.T.shock v) (r.ratio v)
def plan : AllocationPrices Bool r.Node := ⟨r.p,fun i v => C (r.T.shock v) (r.ratio v) i⟩
def W (i : Bool) (v : r.Node) := discountProbability r.E r.T v * r.factor i v * r.Z i (r.label v)

lemma pp (v : r.Node) : 0 < r.p v :=
  mul_pos (mul_pos (discountProbability_pos r.E r.T v) (r.lp v)) (m_pos _ (r.rp v))
lemma cp (i : Bool) (v : r.Node) : 0 < r.plan.consumption i v := C_pos _ (r.rp v) i
lemma fp (i : Bool) (v : r.Node) : 0 < r.factor i v := by
  apply mul_pos (r.lp v)
  split
  · exact one_pos
  exact pow_pos (r.rp v) _
lemma clear (v : r.Node) : (∑ i, r.plan.consumption i v) = r.E.resources (r.T.shock v) :=
  (C_sum (r.T.shock v) (r.rp v)).trans (unit_resources r.feasible _).symm

lemma q (v : r.Node) (i : Bool) : nodeQ r.E r.T r.plan v i = (r.factor i v)⁻¹ := by
  change discountProbability r.E r.T v * r.E.taste i (r.T.shock v) *
    (C (r.T.shock v) (r.ratio v) i) ^ (-r.E.gamma i) / r.p v = _
  rw [mul_assoc, static r.feasible _ (r.rp v), p, factor]
  have h := (m_pos (r.T.shock v) (r.rp v)).ne'
  have h' := (discountProbability_pos r.E r.T v).ne'
  have h'' := (r.lp v).ne'
  have h''' := (r.rp v).ne'
  cases i <;> simp only [if_true, if_false, Bool.false_eq_true] <;> field_simp <;> ring


lemma factor_step (i : Bool) (v : r.Node) :
    r.factor i (r.T.parent v) = r.factor i v ∨
    (r.factor i (r.T.parent v) ≤ r.factor i v ∧ r.Z i (r.label v) = 0) := by
  by_cases hv : v = r.T.root
  · subst v
    rw [r.T.parent_root]
    exact Or.inl rfl
  have hc := r.comp _ _ (r.possible v)
  rw [← r.transition] at hc
  cases i <;> simp only [factor, if_true, Bool.false_eq_true, if_false,mul_one] <;>
    rw [l.eq_1 r v,dif_neg hv] <;> split_ifs with h
  · rcases h.eq_or_lt with h|h
    · rw [h]
      exact .inl rfl
    exact .inr ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (r.rp _).le h.le _) (r.lp _).le,
      hc.1 h⟩
  · exact .inl (div_mul_cancel₀ _ (pow_pos (r.rp v) 3).ne').symm
  · exact .inl rfl
  · refine .inr ⟨?_,hc.2 (lt_of_not_ge h)⟩
    rw [le_div_iff₀ (pow_pos (r.rp _) _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (r.rp v).le (le_of_not_ge h) _) (r.lp _).le

lemma W_nn (i : Bool) (v : r.Node) : 0 ≤ r.W i v :=
  mul_nonneg (mul_pos (discountProbability_pos r.E r.T v) (r.fp i v)).le (r.Znn _ _)

lemma child (i : Bool) {v j : r.Node} (hj : j ∈ r.T.children v) :
    r.W i j = discountProbability r.E r.T v * r.factor i v *
      (r.E.beta * (r.E.transition (r.T.shock v) (r.T.shock j) *
        r.Z i (step (r.label v) (r.T.shock j)))) := by
  obtain ⟨hne,hpar⟩ := (r.T.child_iff v j).mp hj
  have hdep := r.T.depth_parent j hne
  rw [hpar] at hdep
  have hdisc : discountProbability r.E r.T j =
      discountProbability r.E r.T v * r.E.beta * r.E.transition (r.T.shock v) (r.T.shock j) := by
    rw [discountProbability,discountProbability,← hdep,pow_succ,r.T.child_probability v j hj]
    ring
  have hh := r.transition j
  rw [hpar] at hh
  rw [W, ← hh, hdisc]
  have hs := r.factor_step i j
  rw [hpar] at hs
  rcases hs with h | ⟨_,h⟩ <;> rw [h] <;> ring


lemma balance (i : Bool) (v : r.Node) :
    r.W i v = r.p v * (r.plan.consumption i v - r.E.floor i (r.T.shock v)) +
      ∑ j ∈ r.T.children v, r.W i j := by
  have hh : (∑ j ∈ r.T.children v, r.W i j) =
      discountProbability r.E r.T v * r.factor i v *
        (r.E.beta * ∑ s, r.E.transition (r.T.shock v) s * r.Z i (step (r.label v) s)) := by
    rw [← sum_by_shock r.E r.T v (fun s => r.Z i (step (r.label v) s))]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j hj => r.child i hj)
  rw [hh,W,r.recZ, r.state, mul_add]
  apply congrArg₂ (· + ·)
  swap
  · rfl
  have hb : floor 0 (r.T.shock v) true = floor r.v (r.T.shock v) true := by
    cases r.T.shock v <;> rfl
  change _ = r.p v * (C (r.T.shock v) (r.ratio v) i - floor r.v (r.T.shock v) i)
  have hp := (r.rp v).ne'
  cases i <;> simp only [factor,surplus,A,B,r.state,← show r.ratio v = r.t (r.label v) from rfl,
    if_true,if_false, Bool.false_eq_true, hb,p] <;> field_simp <;> ring

end Run
end MarkovEquilibrium.Revision.Seven
