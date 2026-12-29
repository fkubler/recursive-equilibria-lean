import MarkovEquilibrium.TwoPath
import MarkovEquilibrium.Restriction
import MarkovEquilibrium.Statements

/-!
The budget closure and continuous Markov policy for two households. The
intermediate value argument applies to any solution of the stationary band
equations. In the acyclic case the final theorem has no existence assumptions.
-/
noncomputable section
namespace MarkovEquilibrium.TwoPath
open Set Classical Model TwoAcyclic TwoPV TreeProbability Continuation ContinuationAccounting
open Statements
variable {S J : Type*} [Fintype S] [Countable J]
variable (M : Economy Bool S) (T : EventTree M J) (H : S → Band)

def f (h : Bool) (x : ℝ) (n : J) := (plan M T H x).price n * M.pledgeable h (T.shock n)
def B (h : Bool) (x : ℝ) := A M T H x h T.root - ∑' n, f M T H h x n
omit [Countable J] in
lemma f_nonneg (h : Bool) (x : ℝ) (n : J) : 0 ≤ f M T H h x n :=
  mul_nonneg (p_pos M T H x n).le (M.pledgeable_nonneg _ _)

omit [Countable J] in
lemma f_sum (sol : ∀ s, (econ M).data.Solves s H) (h : Bool) (x : ℝ) :
    Summable (f M T H h x) :=
  state_sum M T H sol x (M.pledgeable h) (M.pledgeable_nonneg h)

lemma total_val (sol : ∀ s, (econ M).data.Solves s H) (x : ℝ) :
    (∑' n, f M T H false x n) + (∑' n, f M T H true x n) =
      A M T H x false T.root + A M T H x true T.root := by
  have hh := sum_wealth_eq_dividendValue M T (inner M T H sol x) T.root
  simp only [Fintype.sum_bool, wealth_eq M T H sol, dividendValue, subtreeFlow, root_ancestor,
    if_true, Economy.slack,mul_add] at hh
  rw [add_comm, add_comm (A M T H x false _), ← (f_sum M T H sol true x).tsum_add
    (f_sum M T H sol false x)]
  exact hh.symm

theorem budget (sol : ∀ s, (econ M).data.Solves s H) :
    ∃ x, ∀ h, B M T H h x = 0 := by
  have cf : ∀ h n, Continuous fun x => f M T H h x n :=
    fun _ n => (p_cont M T H n).mul continuous_const
  have ct : Continuous fun x => (∑' n, f M T H false x n) + ∑' n, f M T H true x n := by
    simp_rw [total_val M T H sol]
    exact (A_cont M T H false _).add (A_cont M T H true _)
  have cb : Continuous (B M T H false) :=
    (A_cont M T H false T.root).sub (continuous_part (f_nonneg M T H false) (f_nonneg M T H true)
      (f_sum M T H sol false) (f_sum M T H sol true) (cf false) (cf true) ct)
  have hz : ∀ x, B M T H false x + B M T H true x = 0 := by
    intro x
    unfold B
    linarith only [total_val M T H sol x]
  let R := H (T.shock T.root)
  have hroot : ∀ h x, val H h (T.shock T.root) x = 0 → B M T H h x ≤ 0 := by
    intro h x he
    rw [B,A,K_root,val_fixed,he,mul_zero]
    exact sub_nonpos.mpr (tsum_nonneg (f_nonneg M T H h x))
  have hl := hroot false R.a R.zero₁
  have hr : 0 ≤ B M T H false R.b := by linarith [hroot true R.b R.zero₂,hz R.b]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc R.lt.le cb.continuousOn
    (show (0:ℝ) ∈ Icc (B M T H false R.a) (B M T H false R.b) from ⟨hl,hr⟩)
  refine ⟨x, ?_⟩
  rintro (_|_)
  · exact hx
  · linarith [hz x]

theorem equilibrium (sol : ∀ s, (econ M).data.Solves s H) :
    ∃ x, PaperCE.Equilibrium M T (plan M T H x) := by
  obtain ⟨x,hx⟩ := budget M T H sol
  have hi := inner M T H sol x
  refine ⟨x,PaperCE.equilibrium_of_zero_net hi ?_⟩
  intro h
  have he := hx h
  rw [B, ← wealth_eq M T H sol, infiniteWealth] at he
  simp only [root_ancestor, if_true] at he
  rw [← (netFlow_summable M T hi h).tsum_sub (f_sum M T H sol h x)] at he
  rw [← he]
  apply tsum_congr
  intro n
  dsimp [f,Economy.endowment]
  ring

def post (s : S) (k : ℝ) : Bool → ℝ := normalizedInverse fun h => m M h s k
def input (w : Bool → ℝ) := Real.log (w false / w true)
def policy (x : StateSpace Bool S) : ObservationSpace Bool :=
  let k := (H x.1).L (input x.2.val)
  (fun h => c M h x.1 k,post M x.1 k)

lemma post_mem (s : S) (k : ℝ) : post M s k ∈ (WeightDomain : Set (Bool → ℝ)) :=
  normalizedInverse_mem _ (fun i => m_pos M i _ _)

lemma input_post (s : S) (k : ℝ) : input (post M s k) = k := by
  have hs : 0 < ∑ i, (m M i s k)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (m_pos M i _ _)) Finset.univ_nonempty
  have hm := m_pos M true s k
  unfold input post normalizedInverse
  dsimp only
  rw [div_div_div_cancel_right₀ hs.ne',m_ratio, mul_inv_rev, mul_div_cancel_left₀ _
    (inv_ne_zero hm.ne'),←Real.exp_neg,neg_neg,Real.log_exp]

omit [Countable J] in
lemma plan_weight (x : ℝ) (n : J) :
    nodeWeights M T (plan M T H x) n = post M (T.shock n) (K M T H x n) := by
  have h : nodeQ M T (plan M T H x) n =
      fun i => (raw M T H x n)⁻¹ * m M i (T.shock n) (K M T H x n) := by
    funext i
    rw [q_eq,div_eq_inv_mul]
  rw [nodeWeights,h,Restriction.normalizedInverse_scale _ (inv_ne_zero (raw_pos M T H x n).ne')]
  rfl

lemma valid_policy (x : StateSpace Bool S) : ValidObservation (policy M H x) :=
  ⟨fun _ => c_pos M _ _ _,post_mem M _ _⟩

omit [Countable J] in
lemma represents_policy (x : ℝ) : Represents M T (policy M H) (plan M T H x) := by
  intro n
  have hw := normalizedInverse_mem _ (fun h => q_pos M T H x h (T.parent n))
  refine ⟨hw, ?_⟩
  have he : (H (T.shock n)).L (input (nodeWeights M T (plan M T H x) (T.parent n))) =
      K M T H x n := by
    rw [plan_weight,input_post]
    by_cases h : n = T.root
    · rw [h,T.parent_root,K_fixed]
    · exact (K_edge M T H x h).symm
  simp only [observation,policy,he,plan_weight M T H x n]
  rfl

lemma post_cont (s : S) : Continuous (post M s) := by
  have hi : ∀ h, Continuous (fun x => (m M h s x)⁻¹) :=
    fun h => (m_cont M h s).inv₀ fun x => (m_pos M h _ _).ne'
  apply continuous_pi
  intro h
  exact (hi h).div (continuous_finset_sum _ (fun j _ => hi j)) (fun x =>
    (Finset.sum_pos (fun j _ => inv_pos.mpr (m_pos M j s x)) Finset.univ_nonempty).ne')

theorem policy_cont [TopologicalSpace S] [DiscreteTopology S] : Continuous (policy M H) := by
  apply continuous_prod_of_discrete_left.mpr
  intro s
  have cw : ∀ h, Continuous (fun w : ↥(WeightDomain (H := Bool)) => w.val h) :=
    fun h => (continuous_apply h).comp continuous_subtype_val
  have ci : Continuous (fun w : ↥(WeightDomain (H := Bool)) => input w.val) :=
    ((cw false).div (cw true) (fun w => (w.property.1 true).ne')).log
      (fun w => (div_pos (w.property.1 false) (w.property.1 true)).ne')
  have hc := (H s).continuous.comp ci
  exact (continuous_pi (fun h => (c_cont M h s).comp hc)).prodMk ((post_cont M s).comp hc)

/-- Theorem 2, Steps 4 and 5, and the last part of Theorem 3. -/
theorem markov_of_bands [TopologicalSpace S] [DiscreteTopology S]
    (sol : ∀ s, (econ M).data.Solves s H) :
    Continuous (policy M H) ∧ (∀ y, ValidObservation (policy M H y)) ∧
      ∃ z, PaperCE.Equilibrium M T z ∧ Represents M T (policy M H) z := by
  obtain ⟨x,hx⟩ := equilibrium M T H sol
  exact ⟨policy_cont M H,valid_policy M H,_,hx,represents_policy M T H x⟩

/-- Theorem 3. The graph condition is a topological ordering on transient states
with each absorbing state allowed its unit self-loop. -/
theorem theorem3 [TopologicalSpace S] [DiscreteTopology S] {rank : S → ℕ}
    (h : (econ M).data.Ranked rank) :
    ∃ P, Continuous P ∧ (∀ y, ValidObservation (P y)) ∧
      ∃ z, PaperCE.Equilibrium M T z ∧ Represents M T P z := by
  obtain ⟨B,sol⟩ := (econ M).data.stationary_bands h
  exact ⟨_,markov_of_bands M T B sol⟩

end MarkovEquilibrium.TwoPath
