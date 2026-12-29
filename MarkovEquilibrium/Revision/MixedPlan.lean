import MarkovEquilibrium.Revision.MixedPath

/-! The monetary recursions yield actual present values on the infinite
tree. The household initially at its floor receives no pledgeable income. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Mixed
open Model TreeProbability Shock Node TwoPV Continuation ContinuationAccounting PaperCE
open UniformTightness
set_option maxHeartbeats 1200000

namespace Run
variable (r : Run)

lemma total (v : Node) : (∑ i, r.W i v) = r.p v * E.slack (T.shock v) +
    ∑ j ∈ T.children v, ∑ i, r.W i j := by
  conv_lhs => arg 2; ext i; rw [r.balance]
  rw [Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_comm (s := Finset.univ) (t := T.children v), r.clear, resources_sub_floor_sum]

lemma p_sum : Summable r.p := by
  have h := summable_balance E T
    (fun n => Finset.sum_nonneg fun i _ => r.W_nn i n)
    (fun n => (mul_pos (r.pp n) (E.pledgeable_sum_pos (T.shock n))).le) r.total
  apply Summable.of_nonneg_of_le (fun n => (r.pp n).le) _ (h.div_const (slackFloor E))
  intro n
  exact (le_div_iff₀ (slackFloor_pos E)).mpr
    (mul_le_mul_of_nonneg_left (slackFloor_le E _) (r.pp n).le)

lemma W_bound (i : Bool) (v : Node) : r.W i v ≤ r.p v * 10000000 := by
  rw [W, p, mul_assoc (discountProbability E T v * r.l v)]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (discountProbability_pos E T v) (r.lp v)).le
  cases v with
  | visit n =>
    have hx := r.xb n
    have ha : (1:ℝ)/10000 ≤ m a (r.x n) := by
      change (1:ℝ)/10000 ≤ 1/10000 * (1 + 100 * r.x n)^3
      exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by linarith [hx.1]))
    have hc : m c (r.x n) ≤ 500 := by
      change (1000:ℝ)/39 * (1+1/100 * r.x n)^3 ≤ 500
      have h : 0 ≤ 1 + 1/100 * r.x n := by linarith [hx.1]
      linarith only [pow_le_pow_left₀ h (show 1 + 1/100 * r.x n ≤ 2 by linarith [hx.2]) 3]
    cases i
    · change 0 ≤ m a (r.x n) * _
      linarith
    · change S (r.x n) ≤ m a (r.x n) * _
      unfold S
      have hc' : m c (r.x n) ≤ 100 := by
        change (1000:ℝ)/39 * (1+1/100 * r.x n)^3 ≤ 100
        have h : 0 ≤ 1 + 1/100 * r.x n := by linarith [hx.1]
        linarith only [pow_le_pow_left₀ h (show 1 + 1/100 * r.x n ≤ 3/2 by linarith [hx.2]) 3]
      linarith only [ha, hc', B_le a (r.xp n), B_le c (r.xp n)]
  | back n =>
    cases i <;> simp only [raw,state,ratio] <;>
      linarith only [A_le b (r.yp n),m_pos b (r.yp n)]
  | exit n k =>
    cases i <;> simp only [raw,state,ratio] <;>
      linarith only [A_le c (r.xp n),B_le c (r.xp n),m_pos c (r.xp n)]

lemma W_sum (i : Bool) : Summable (r.W i) :=
  Summable.of_nonneg_of_le (r.W_nn i) (r.W_bound i) (r.p_sum.mul_right _)

lemma pay_sum (i : Bool) : Summable fun v => r.p v * r.plan.consumption i v := by
  apply Summable.of_nonneg_of_le (fun v => (mul_pos (r.pp v) (r.cp i v)).le) _ r.p_sum
  intro v
  apply mul_le_of_le_one_right (r.pp v).le
  have h := r.clear v
  rw [resources] at h
  exact (Finset.single_le_sum (fun j _ => (r.cp j v).le) (Finset.mem_univ i)).trans_eq h

lemma pv : Summable (fun v => r.plan.price v * E.resources (T.shock v)) := by
  simp only [resources, mul_one]
  exact r.p_sum

lemma wealth (i : Bool) (v : Node) :
    infiniteWealth E T i r.plan.price (r.plan.consumption i) v = r.W i v := by
  have hi := price_endowment E T r.p r.pp r.pv i
  have hf : Summable (fun v => r.p v * E.floor i (T.shock v)) := by
    apply Summable.of_nonneg_of_le (fun n => (mul_pos (r.pp n) (E.floor_pos _ _)).le) _ hi
    exact fun n => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (E.pledgeable_nonneg i _)) (r.pp n).le
  have h : Summable (fun v => r.p v * (r.plan.consumption i v - E.floor i (T.shock v))) := by
    simp only [mul_sub]
    exact (r.pay_sum i).sub hf
  exact balance_value E T (r.W_nn i) (r.W_sum i) h (r.balance i) v

lemma incoming (i : Bool) (v : Node) :
    incomingQ E T (nodeQ E T r.plan T.root) r.plan i v = (r.factor i (prev v))⁻¹ := by
  unfold incomingQ
  split_ifs with h
  · subst v
    exact r.q (visit 0) i
  exact r.q _ i

lemma inner : InnerConfiguration E T (nodeQ E T r.plan T.root) r.plan := by
  refine ⟨fun i => by rw [r.q]; exact inv_pos.mpr (r.fp _ _),r.pp,r.cp,r.clear,r.pv,?_,?_,?_⟩
  · intro i v
    rw [r.wealth]
    exact r.W_nn _ _
  · intro i v
    rw [r.q, r.incoming]
    simp only [← one_div]
    exact one_div_le_one_div_of_le (r.fp i (prev v))
      ((r.factor_step i v).elim (fun h => h.le) (fun h => h.1))
  · intro i v
    rw [r.q, r.incoming, r.wealth]
    rcases r.factor_step i v with h | h
    · rw [h, sub_self, zero_mul]
    rw [h.2, mul_zero]

theorem equilibrium : Equilibrium E T r.plan := by
  apply equilibrium_of_zero_net r.inner
  have h0 := r.wealth false T.root
  have he : ∀ v, E.endowment false (T.shock v) = E.floor false (T.shock v) := by
    intro v
    simp [Economy.endowment,E]
  have h : (∑' v, r.plan.price v * (r.plan.consumption false v - E.endowment false (T.shock v))) = 0 := by
    simp only [infiniteWealth,root_ancestor,if_true] at h0
    simp_rw [he]
    exact h0.trans (show r.W false (visit 0) = 0 by simp [W,raw])
  rintro (_|_)
  · exact h
  have hd : (fun v => r.plan.price v * (r.plan.consumption true v - E.endowment true (T.shock v))) =
      fun v => -(r.plan.price v * (r.plan.consumption false v - E.endowment false (T.shock v))) := by
    funext v
    have hc := r.clear v
    rw [Economy.resources,Fintype.sum_bool,Fintype.sum_bool] at hc
    linear_combination r.plan.price v * hc
  rw [hd,tsum_neg,h,neg_zero]

end Run
end MarkovEquilibrium.Revision.Mixed
