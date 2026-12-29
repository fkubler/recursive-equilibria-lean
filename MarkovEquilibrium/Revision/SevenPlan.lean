import MarkovEquilibrium.Revision.SevenPath

/-! The monetary recursions yield actual present values on the infinite
tree. The household initially at its floor receives no pledgeable income. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven
open Model TreeProbability Shock Label TwoPV Continuation ContinuationAccounting PaperCE
open UniformTightness
set_option maxHeartbeats 1200000

namespace Run
variable (r : Run)

lemma total (v : r.Node) : (∑ i, r.W i v) = r.p v * r.E.slack (r.T.shock v) +
    ∑ j ∈ r.T.children v, ∑ i, r.W i j := by
  conv_lhs => arg 2; ext i; rw [r.balance]
  rw [Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_comm (s := Finset.univ) (t := r.T.children v), r.clear, resources_sub_floor_sum]

lemma p_sum : Summable r.p := by
  have h := summable_balance r.E r.T
    (fun n => Finset.sum_nonneg fun i _ => r.W_nn i n)
    (fun n => (mul_pos (r.pp n) (r.E.pledgeable_sum_pos (r.T.shock n))).le) r.total
  apply Summable.of_nonneg_of_le (fun n => (r.pp n).le) _ (h.div_const (slackFloor r.E))
  intro n
  exact (le_div_iff₀ (slackFloor_pos r.E)).mpr
    (mul_le_mul_of_nonneg_left (slackFloor_le r.E _) (r.pp n).le)

def ratioValue (i : Bool) (l : Label) :=
  (if i then (1:ℝ) else r.t l ^ 3) * r.Z i l / m (st l) (r.t l)

lemma W_sum (i : Bool) : Summable (r.W i) := by
  obtain ⟨K,hK⟩ := (Set.finite_range (r.ratioValue i)).bddAbove
  apply Summable.of_nonneg_of_le (r.W_nn i) _ (r.p_sum.mul_right K)
  intro v
  have hv := mul_le_mul_of_nonneg_left (hK (Set.mem_range_self (f := r.ratioValue i) (r.label v)))
    (r.pp v).le
  refine le_trans (le_of_eq ?_) hv
  have hp := (m_pos (r.T.shock v) (r.rp v)).ne'
  simp only [W,factor,ratioValue,p,r.state,← show r.ratio v = r.t (r.label v) from rfl]
  field_simp
  <;> ring

lemma pay_sum (i : Bool) : Summable fun v => r.p v * r.plan.consumption i v := by
  apply Summable.of_nonneg_of_le (fun v => (mul_pos (r.pp v) (r.cp i v)).le) _ r.p_sum
  intro v
  apply mul_le_of_le_one_right (r.pp v).le
  have h := r.clear v
  rw [unit_resources r.feasible] at h
  exact (Finset.single_le_sum (fun j _ => (r.cp j v).le) (Finset.mem_univ i)).trans_eq h

lemma pv : Summable (fun v => r.plan.price v * r.E.resources (r.T.shock v)) := by
  simp only [unit_resources r.feasible, mul_one]
  exact r.p_sum

lemma wealth (i : Bool) (v : r.Node) :
    infiniteWealth r.E r.T i r.plan.price (r.plan.consumption i) v = r.W i v := by
  have hi := price_endowment r.E r.T r.p r.pp r.pv i
  have hf : Summable (fun v => r.p v * r.E.floor i (r.T.shock v)) := by
    apply Summable.of_nonneg_of_le (fun n => (mul_pos (r.pp n) (r.E.floor_pos _ _)).le) _ hi
    exact fun n => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (r.E.pledgeable_nonneg i _)) (r.pp n).le
  have h : Summable (fun v => r.p v * (r.plan.consumption i v - r.E.floor i (r.T.shock v))) := by
    simp only [mul_sub]
    exact (r.pay_sum i).sub hf
  exact balance_value r.E r.T (r.W_nn i) (r.W_sum i) h (r.balance i) v

lemma incoming (i : Bool) (v : r.Node) :
    incomingQ r.E r.T (nodeQ r.E r.T r.plan r.T.root) r.plan i v = (r.factor i (r.T.parent v))⁻¹ := by
  unfold incomingQ
  split_ifs with h
  · subst v
    exact r.q r.T.root i
  exact r.q _ i

lemma inner : InnerConfiguration r.E r.T (nodeQ r.E r.T r.plan r.T.root) r.plan := by
  refine ⟨fun i => by rw [r.q]; exact inv_pos.mpr (r.fp _ _),r.pp,r.cp,r.clear,r.pv,?_,?_,?_⟩
  · intro i v
    rw [r.wealth]
    exact r.W_nn _ _
  · intro i v
    rw [r.q, r.incoming]
    simp only [← one_div]
    exact one_div_le_one_div_of_le (r.fp i (r.T.parent v))
      ((r.factor_step i v).elim (fun h => h.le) (fun h => h.1))
  · intro i v
    rw [r.q, r.incoming, r.wealth]
    rcases r.factor_step i v with h | h
    · rw [h, sub_self, zero_mul]
    rw [W, h.2, mul_zero,mul_zero]

theorem equilibrium : Equilibrium r.E r.T r.plan := by
  apply equilibrium_of_zero_net r.inner
  have h0 := r.wealth false r.T.root
  have he : ∀ v, r.E.endowment false (r.T.shock v) = r.E.floor false (r.T.shock v) := by
    intro v
    simp [Economy.endowment,E,economy]
  have h : (∑' v, r.plan.price v * (r.plan.consumption false v - r.E.endowment false (r.T.shock v))) = 0 := by
    simp only [infiniteWealth,root_ancestor,if_true] at h0
    simp_rw [he]
    exact h0.trans (show r.W false r.T.root = 0 by unfold W; rw [show r.Z false (r.label r.T.root) = 0 from rfl, mul_zero])
  rintro (_|_)
  · exact h
  have hd : (fun v => r.plan.price v * (r.plan.consumption true v - r.E.endowment true (r.T.shock v))) =
      fun v => -(r.plan.price v * (r.plan.consumption false v - r.E.endowment false (r.T.shock v))) := by
    funext v
    have hc := r.clear v
    rw [Economy.resources,Fintype.sum_bool,Fintype.sum_bool] at hc
    linear_combination r.plan.price v * hc
  rw [hd,tsum_neg,h,neg_zero]

end Run
end MarkovEquilibrium.Revision.Seven
