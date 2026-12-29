import MarkovEquilibrium.Revision.JumpResidual

/-! Appendix C.2. The scalar budget equals the signed present value on
the original positive-probability histories. The tree and the division
of pledgeable income are arbitrary. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Jump
open Set Classical Model Real Statements TreeProbability TwoPV Continuation ContinuationAccounting
open TwoPath (m m_pos m_ratio ratio post)
variable {S J : Type*} [Fintype S]
variable (M : Economy Bool S) (T : EventTree M J) (H : S → Piece)

lemma F_fixed (sol : Consistent M H) (h : Bool) (s : S) (x : ℝ) :
    F M H h s x = factor x ((H s).L x) * F M H h s ((H s).L x) := by
  rw [F_rec M H sol h s x,F_rec M H sol h s ((H s).L x)]
  unfold cost
  rw [(H s).idempotent,fe le_rfl]
  ring

lemma ratio_eq (s t : S) (x y : ℝ) :
    ratio M s t x y = factor x y * (m M true t y / m M true s x) := by
  have h := div_pos (m_pos M true t y) (m_pos M true s x)
  rw [ratio,m_ratio,m_ratio,factor,max_mul_of_nonneg _ _ h.le,one_mul,max_comm]
  congr 1
  rw [exp_sub,exp_neg,exp_neg]
  field_simp [(m_pos M true s x).ne']
  ring

def dividend (h : Bool) (x : ℝ) (n : J) :=
  (plan M T H x).price n / m M true (T.shock n) (K M T H x n) *
    F M H h (T.shock n) (K M T H x n)

lemma div_nn (sol : Consistent M H) (h : Bool) (x : ℝ) (n : J) :
    0 ≤ dividend M T H h x n := mul_nonneg
  (div_pos (p_pos M T H x n) (m_pos M _ _ _)).le (F_nn M H sol _ _ _)

lemma div_sum (sol : Consistent M H) (h : Bool) (x : ℝ) :
    Summable (dividend M T H h x) := by
  apply Summable.of_nonneg_of_le (div_nn M T H sol h x) _
    ((A_sum M T H sol x false).add (A_sum M T H sol x true))
  intro n
  let k := K M T H x n
  let i := T.shock n
  let p := (plan M T H x).price n
  change p / m M true i k * F M H h i k ≤
    p / m M false i k * (H i).H₁ k + p / m M true i k * (H i).H₂ k
  apply le_trans (mul_le_mul_of_nonneg_left (F_le M H sol h i k)
    (div_pos (p_pos M T H x n) (m_pos M true i k)).le)
  apply le_of_eq
  rw [U,m_ratio,exp_neg]
  field_simp [(m_pos M true i k).ne']
  ring

lemma div_child (sol : Consistent M H) (h : Bool) (x : ℝ)
    {n j : J} (hj : j ∈ T.children n) :
    dividend M T H h x j =
      (plan M T H x).price n / m M true (T.shock n) (K M T H x n) *
        (M.beta * (M.transition (T.shock n) (T.shock j) * F M H h (T.shock j) (K M T H x n))) := by
  obtain ⟨hne,hpar⟩ := (T.child_iff n j).mp hj
  have hdep := T.depth_parent j hne
  rw [hpar] at hdep
  have hdisc : discountProbability M T j =
      discountProbability M T n * M.beta * M.transition (T.shock n) (T.shock j) := by
    rw [discountProbability,discountProbability,← hdep,pow_succ,T.child_probability n j hj]
    ring
  rw [dividend,show (plan M T H x).price j = discountProbability M T j * raw M T H x j from rfl]
  rw [raw_edge M T H x hne,hpar,K_edge M T H x hne,hpar,ratio_eq,hdisc,
    F_fixed M H sol h (T.shock j) (K M T H x n)]
  simp only [plan]
  field_simp [(m_pos M _ _ _).ne']
  ring

lemma div_balance (sol : Consistent M H) (h : Bool) (x : ℝ) (n : J) :
    dividend M T H h x n = (plan M T H x).price n * M.pledgeable h (T.shock n) +
      ∑ j ∈ T.children n, dividend M T H h x j := by
  let k := K M T H x n
  let p := (plan M T H x).price n
  let r := m M true (T.shock n) k
  have hr : 0 < r := m_pos M _ _ _
  have hh : (∑ j ∈ T.children n, dividend M T H h x j) =
      p/r * Q M (T.shock n) (fun s => F M H h s k) := by
    rw [Q,← sum_by_shock M T n (fun s => F M H h s k)]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j hj => div_child M T H sol h x hj)
  rw [hh,dividend,F_rec M H sol,cost,K_fixed,fe le_rfl,one_mul,one_mul]
  change p/r * (r * M.pledgeable h (T.shock n) + _) = p * M.pledgeable h (T.shock n) + _
  field_simp
  ring

lemma div_root (sol : Consistent M H) (x : ℝ) (hx : R M H (T.shock T.root) x = 0) (h : Bool) :
    A M T H x h T.root = dividend M T H h x T.root := by
  rw [R_fixed M H sol] at hx
  let i := T.shock T.root
  let k := K M T H x T.root
  have e : R M H i k = 0 := by
    unfold k
    rw [K_root]
    exact (mul_eq_zero.mp hx).resolve_left (fp _ _).ne'
  cases h
  · rw [other M H sol] at e
    change (plan M T H x).price T.root / m M false i k * (H i).H₁ k =
      (plan M T H x).price T.root / m M true i k * F M H false i k
    rw [← sub_eq_zero.mp e,m_ratio,exp_neg]
    field_simp [(m_pos M true i k).ne']
    ring
  · rw [R] at e
    change (plan M T H x).price T.root / m M true i k * (H i).H₂ k =
      (plan M T H x).price T.root / m M true i k * F M H true i k
    rw [sub_eq_zero.mp e]

theorem equilibrium [Countable J] (sol : Consistent M H)
    (geo : Geometry (fun s => (H s).L)) :
    ∃ x, PaperCE.Equilibrium M T (plan M T H x) := by
  obtain ⟨x,hx⟩ := budget M H sol geo (T.shock T.root)
  have hi := inner M T H sol x
  refine ⟨x,PaperCE.equilibrium_of_zero_net hi ?_⟩
  intro h
  have sf := state_sum M T H sol x (M.pledgeable h) (M.pledgeable_nonneg h)
  have hd := balance_value M T (div_nn M T H sol h x) (div_sum M T H sol h x) sf
    (div_balance M T H sol h x) T.root
  rw [← div_root M T H sol x hx h,← wealth_eq M T H sol] at hd
  simp only [subtreeFlow,infiniteWealth,root_ancestor,if_true] at hd
  have e := sub_eq_zero.mpr hd.symm
  rw [← (netFlow_summable M T hi h).tsum_sub sf] at e
  rw [← e]
  apply tsum_congr
  intro n
  dsimp [Economy.endowment]
  ring

theorem finite [Countable J] (sol : Consistent M H)
    (geo : Geometry (fun s => (H s).L)) :
    ∃ z, PaperCE.Equilibrium M T z ∧ Represents M T (policy M H) z ∧ (Support M T z).Finite := by
  obtain ⟨x,hx⟩ := equilibrium M T H sol geo
  obtain ⟨G,hG⟩ := sol.targets
  let y := K M T H x
  have step (n : J) : y n = (H (T.shock n)).L (y (T.parent n)) := by
    by_cases e : n = T.root
    · rw [e,T.parent_root]
      exact (K_fixed M T H x _).symm
    · exact K_edge M T H x e
  have changes (n : J) (ne : y n ≠ y (T.parent n)) : y n ∈ G := by
    rcases hG (T.shock n) (y (T.parent n)) with h|h
    · exact (ne ((step n).trans h)).elim
    · rwa [step]
  obtain ⟨B,hB,hb⟩ := count_targets M T y G changes
  refine ⟨_,hx,represents_policy M T H x,((bound_iff M T _ (G.card+1)).mp ?_).1⟩
  apply bound_of_scalar M T _ y (post M (T.shock T.root)) _ ⟨B,hB,hb⟩
  intro n
  rw [plan_weight,post_independent M (T.shock n) (T.shock T.root)]

end MarkovEquilibrium.Revision.Jump
