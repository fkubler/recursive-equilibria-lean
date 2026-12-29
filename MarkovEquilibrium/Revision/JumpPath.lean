import MarkovEquilibrium.Revision.Intervals
import MarkovEquilibrium.Revision.Sweep

/-!
Two-household path construction for a discontinuous adjustment rule.
The event-tree accounting below adapts TwoPath and TwoEquilibrium of the
supplied project. Compactness of the interval has been replaced by the
finiteness of change destinations. No policy continuity is assumed.
-/
noncomputable section
namespace MarkovEquilibrium.Revision.Jump
open Set Classical Model TwoAcyclic TwoPV TreeProbability Continuation ContinuationAccounting
open Statements
open TwoPath (econ c m c_pos m_pos m_ratio c_sum c_cont m_cont ratio ratio_pos ratio_bound
  post post_mem input input_post)
open scoped Topology
variable {S J : Type*} [Fintype S]

/-- Either the ratios coalesce or the reference ratio is kept. -/
def Linked (L : S → ℝ → ℝ) (z x : ℝ) : Prop :=
  ∃ C : Set ℝ, x ∈ C ∧ ∀ y ∈ C, ∀ t, L t y = L t z ∨ (L t z = z ∧ L t y ∈ C)

/-- Local geometry at an endpoint of a central interval. -/
def Geometry (L : S → ℝ → ℝ) : Prop :=
  ∀ z, ∀ᶠ x in 𝓝 z, ∀ s, L s x = L s z ∨ (L s z = z ∧ (L s x = x ∨
    (((x < z ∧ L s x < x) ∨ (z < x ∧ x < L s x)) ∧ Linked L z (L s x))))

structure Piece where
  L : ℝ → ℝ
  H₁ : ℝ → ℝ
  H₂ : ℝ → ℝ
  pos₁ : ∀ x, 0 ≤ H₁ x
  pos₂ : ∀ x, 0 ≤ H₂ x
  fixed₁ : ∀ x, H₁ (L x) = H₁ x
  fixed₂ : ∀ x, H₂ (L x) = H₂ x
  complementary₁ : ∀ {x}, x < L x → H₁ x = 0
  complementary₂ : ∀ {x}, L x < x → H₂ x = 0
  idempotent : ∀ x, L (L x) = L x

variable (M : Economy Bool S) (T : EventTree M J) (H : S → Piece)

def val (h : Bool) (s : S) := if h then (H s).H₂ else (H s).H₁

structure Consistent : Prop where
  flow : ∀ s h x,
    val H h s x = m M h s ((H s).L x) * (c M h s ((H s).L x) - M.floor h s) +
      M.beta * ∑ t, M.transition s t * val H h t ((H s).L x)
  targets : ∃ F : Finset ℝ, ∀ s x, (H s).L x = x ∨ (H s).L x ∈ F
  bounded : ∃ l u : ℝ, ∀ s x, (H s).L x ∈ Icc l u

lemma val_nonneg (h : Bool) (s : S) (x : ℝ) : 0 ≤ val H h s x := by
  cases h
  · exact (H s).pos₁ x
  · exact (H s).pos₂ x

lemma val_fixed (h : Bool) (s : S) (x : ℝ) : val H h s ((H s).L x) = val H h s x := by
  cases h
  · exact (H s).fixed₁ x
  · exact (H s).fixed₂ x

lemma continuation_eq (sol : Consistent M H) (h : Bool) (s : S) (x : ℝ)
    (hx : (H s).L x = x) :
    val H h s x = m M h s x * (c M h s x - M.floor h s) +
      M.beta * ∑ t, M.transition s t * val H h t x := by
  simpa only [hx] using sol.flow s h x
/-- At an edge the household either sets the price or has zero child wealth. -/
theorem price_or_zero (h : Bool) (s t : S) (x : ℝ) :
    ratio M s t x ((H t).L x) = m M h t ((H t).L x) / m M h s x ∨ val H h t x = 0 := by
  cases h
  · by_cases hu : x < (H t).L x
    · exact Or.inr ((H t).complementary₁ hu)
    apply Or.inl
    apply max_eq_left
    rw [div_le_div_iff₀ (m_pos M _ _ _) (m_pos M _ _ _),m_ratio M s,m_ratio M t]
    have h := Real.exp_le_exp.mpr (neg_le_neg (le_of_not_gt hu))
    linarith only [mul_le_mul_of_nonneg_right h
      (mul_pos (m_pos M true t ((H t).L x)) (m_pos M true s x)).le]
  · by_cases hd : (H t).L x < x
    · exact Or.inr ((H t).complementary₂ hd)
    apply Or.inl
    apply max_eq_right
    rw [div_le_div_iff₀ (m_pos M _ _ _) (m_pos M _ _ _),m_ratio M s,m_ratio M t]
    have h := Real.exp_le_exp.mpr (neg_le_neg (le_of_not_gt hd))
    linarith only [mul_le_mul_of_nonneg_right h
      (mul_pos (m_pos M true t ((H t).L x)) (m_pos M true s x)).le]

/-- Log-ratio recursion with the same clamping convention at the root. -/
def K (x : ℝ) (n : J) : ℝ :=
  (H (T.shock n)).L (if _h : n = T.root then x else K x (T.parent n))
termination_by T.depth n
decreasing_by have := T.depth_parent n _h; omega

lemma K_root (x : ℝ) : K M T H x T.root = (H (T.shock T.root)).L x := by
  rw [K,dif_pos rfl]

lemma K_edge (x : ℝ) {n : J} (hn : n ≠ T.root) :
    K M T H x n = (H (T.shock n)).L (K M T H x (T.parent n)) := by
  rw [K,dif_neg hn]

lemma K_fixed (x : ℝ) (n : J) : (H (T.shock n)).L (K M T H x n) = K M T H x n := by
  rw [K]
  exact (H _).idempotent _

/-- Price divided by discounted node probability. -/
def raw (x : ℝ) (n : J) : ℝ :=
  if _h : n = T.root then 1 else raw x (T.parent n) *
    ratio M (T.shock (T.parent n)) (T.shock n) (K M T H x (T.parent n)) (K M T H x n)
termination_by T.depth n
decreasing_by have := T.depth_parent n _h; omega

lemma raw_root (x : ℝ) : raw M T H x T.root = 1 := by rw [raw,dif_pos rfl]
lemma raw_edge (x : ℝ) {n : J} (hn : n ≠ T.root) :
    raw M T H x n = raw M T H x (T.parent n) *
      ratio M (T.shock (T.parent n)) (T.shock n) (K M T H x (T.parent n)) (K M T H x n) := by
  rw [raw,dif_neg hn]

lemma raw_pos (x : ℝ) (n : J) : 0 < raw M T H x n := by
  by_cases hn : n = T.root
  · rw [hn,raw_root]
    exact zero_lt_one
  · rw [raw_edge M T H x hn]
    exact mul_pos (raw_pos x (T.parent n)) (ratio_pos M _ _ _ _)
termination_by T.depth n
decreasing_by have := T.depth_parent n hn; omega

def plan (x : ℝ) : AllocationPrices Bool J where
  price := fun n => discountProbability M T n * raw M T H x n
  consumption := fun h n => c M h (T.shock n) (K M T H x n)

def A (x : ℝ) (h : Bool) (n : J) :=
  (plan M T H x).price n / m M h (T.shock n) (K M T H x n) * val H h (T.shock n) (K M T H x n)

lemma p_pos (x : ℝ) (n : J) : 0 < (plan M T H x).price n :=
  mul_pos (discountProbability_pos M T n) (raw_pos M T H x n)
lemma A_nonneg (x : ℝ) (h : Bool) (n : J) : 0 ≤ A M T H x h n :=
  mul_nonneg (div_pos (p_pos M T H x n) (m_pos M _ _ _)).le (val_nonneg H h _ _)
lemma q_eq (x : ℝ) (h : Bool) (n : J) :
    nodeQ M T (plan M T H x) n h = m M h (T.shock n) (K M T H x n) / raw M T H x n := by
  simp only [nodeQ,plan,utilityWeight,m]
  field_simp [(discountProbability_pos M T n).ne',(raw_pos M T H x n).ne']
  ring

lemma q_pos (x : ℝ) (h : Bool) (n : J) : 0 < nodeQ M T (plan M T H x) n h := by
  rw [q_eq]
  exact div_pos (m_pos M _ _ _) (raw_pos M T H x n)

theorem q_drop (x : ℝ) (h : Bool) {n : J} (hn : n ≠ T.root) :
    nodeQ M T (plan M T H x) n h ≤ nodeQ M T (plan M T H x) (T.parent n) h := by
  rw [q_eq,q_eq,div_le_div_iff₀ (raw_pos M T H x _) (raw_pos M T H x _),raw_edge M T H x hn]
  have hr := (div_le_iff₀ (m_pos M _ _ _)).mp (ratio_bound M h (T.shock (T.parent n))
    (T.shock n) (K M T H x (T.parent n)) (K M T H x n))
  linarith only [mul_le_mul_of_nonneg_right hr (raw_pos M T H x (T.parent n)).le]

theorem q_compl (x : ℝ) (h : Bool) {n : J} (hn : n ≠ T.root) :
    nodeQ M T (plan M T H x) n h = nodeQ M T (plan M T H x) (T.parent n) h ∨ A M T H x h n = 0 := by
  rcases price_or_zero M H h (T.shock (T.parent n)) (T.shock n) (K M T H x (T.parent n))
    with hr | hz
  · left
    rw [q_eq,q_eq,raw_edge M T H x hn,K_edge M T H x hn,hr]
    field_simp [(raw_pos M T H x _).ne',(m_pos M _ _ _).ne']
    ring
  · right
    rw [A,K_edge M T H x hn,val_fixed,hz,mul_zero]

lemma A_child (x : ℝ) (h : Bool) {n j : J} (hj : j ∈ T.children n) :
    A M T H x h j =
      (plan M T H x).price n / m M h (T.shock n) (K M T H x n) *
        (M.beta * (M.transition (T.shock n) (T.shock j) * val H h (T.shock j) (K M T H x n))) := by
  obtain ⟨hne,hpar⟩ := (T.child_iff n j).mp hj
  have hdep := T.depth_parent j hne
  rw [hpar] at hdep
  have hdisc : discountProbability M T j =
      discountProbability M T n * M.beta * M.transition (T.shock n) (T.shock j) := by
    rw [discountProbability,discountProbability,← hdep,pow_succ,T.child_probability n j hj]
    ring
  rw [A,show (plan M T H x).price j = discountProbability M T j * raw M T H x j from rfl]
  rw [raw_edge M T H x hne,hpar,K_edge M T H x hne,hpar,val_fixed]
  rcases price_or_zero M H h (T.shock n) (T.shock j) (K M T H x n) with hr | hz
  · rw [hr,hdisc]
    simp only [plan]
    field_simp [(m_pos M _ _ _).ne']
    ring
  · simp [hz]

theorem A_balance (sol : Consistent M H) (x : ℝ) (h : Bool) (n : J) :
    A M T H x h n =
      (plan M T H x).price n * ((plan M T H x).consumption h n - M.floor h (T.shock n)) +
      ∑ j ∈ T.children n, A M T H x h j := by
  let k := K M T H x n
  let p := (plan M T H x).price n
  let r := m M h (T.shock n) k
  have hr : 0 < r := m_pos M _ _ _
  have hh : (∑ j ∈ T.children n, A M T H x h j) =
      p/r * (M.beta * ∑ s, M.transition (T.shock n) s * val H h s k) := by
    rw [← sum_by_shock M T n (fun s => val H h s k)]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j hj => A_child M T H x h hj)
  rw [hh,A,continuation_eq M H sol _ _ k (K_fixed M T H x n)]
  change p/r * (r * (c M h (T.shock n) k - M.floor h (T.shock n)) + _) =
    p * (c M h (T.shock n) k - M.floor h (T.shock n)) + _
  field_simp
  ring

theorem total_balance (sol : Consistent M H) (x : ℝ) (n : J) :
    (∑ h, A M T H x h n) = (plan M T H x).price n * M.slack (T.shock n) +
      ∑ j ∈ T.children n, ∑ h, A M T H x h j := by
  conv_lhs => arg 2; ext h; rw [A_balance M T H sol]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_comm (s := Finset.univ) (t := T.children n)]
  have he : (∑ h, (plan M T H x).consumption h n) = M.resources (T.shock n) := c_sum M _ _
  rw [he,ContinuationAccounting.resources_sub_floor_sum]

theorem p_sum (sol : Consistent M H) (x : ℝ) :
    Summable (plan M T H x).price := by
  have hd := summable_balance M T
    (fun n => Finset.sum_nonneg fun h _ => A_nonneg M T H x h n)
    (fun n => (mul_pos (p_pos M T H x n) (M.pledgeable_sum_pos (T.shock n))).le)
    (total_balance M T H sol x)
  apply Summable.of_nonneg_of_le (fun n => (p_pos M T H x n).le) _ (hd.div_const (UniformTightness.slackFloor M))
  intro n
  exact (le_div_iff₀ (UniformTightness.slackFloor_pos M)).mpr
    (mul_le_mul_of_nonneg_left (UniformTightness.slackFloor_le M _) (p_pos M T H x n).le)

theorem state_sum (sol : Consistent M H) (x : ℝ) (g : S → ℝ)
    (hg : ∀ s, 0 ≤ g s) :
    Summable (fun n => (plan M T H x).price n * g (T.shock n)) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (p_pos M T H x n).le (hg _)) _
    ((p_sum M T H sol x).mul_right (∑ s, g s))
  exact fun n => mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := g)
    (fun s _ => hg s) (Finset.mem_univ _)) (p_pos M T H x n).le

theorem A_sum (sol : Consistent M H) (x : ℝ) (h : Bool) :
    Summable (A M T H x h) := by
  let f : S → ℝ → ℝ := fun s y => val H h s y / m M h s y
  obtain ⟨F,hF⟩ := sol.targets
  have ne : (insert x F).Nonempty := ⟨x,Finset.mem_insert_self _ _⟩
  choose y _ hy using fun s => Finset.exists_max_image (insert x F) (f s) ne
  have hs := state_sum M T H sol x (fun s => f s (y s))
    (fun s => div_nonneg (val_nonneg _ _ _ _) (m_pos M _ _ _).le)
  apply Summable.of_nonneg_of_le (A_nonneg M T H x h) _ hs
  intro n
  let rec mem (j : J) : K M T H x j ∈ insert x F := by
    rw [K]
    have next (s : S) (z : ℝ) (hz : z ∈ insert x F) : (H s).L z ∈ insert x F := by
      rcases hF s z with e | e
      · rwa [e]
      · exact Finset.mem_insert_of_mem e
    apply next
    split
    · exact Finset.mem_insert_self _ _
    · exact mem (T.parent j)
  termination_by T.depth j
  decreasing_by have := T.depth_parent j (by assumption); omega
  rw [A,div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hy _ _ (mem n)) (p_pos M T H x n).le

theorem c_sum_price (sol : Consistent M H) (x : ℝ) (h : Bool) :
    Summable fun n => (plan M T H x).price n * (plan M T H x).consumption h n := by
  apply Summable.of_nonneg_of_le (fun n => (mul_pos (p_pos M T H x n) (c_pos M h _ _)).le) _
    (state_sum M T H sol x M.resources (resources_nonneg M))
  intro n
  apply mul_le_mul_of_nonneg_left _ (p_pos M T H x n).le
  rw [← c_sum M (T.shock n) (K M T H x n)]
  exact Finset.single_le_sum (fun j _ => (c_pos M j _ _).le) (Finset.mem_univ h)

theorem wealth_eq (sol : Consistent M H) (x : ℝ) (h : Bool) (n : J) :
    infiniteWealth M T h (plan M T H x).price ((plan M T H x).consumption h) n = A M T H x h n := by
  have sf : Summable fun j => (plan M T H x).price j *
      ((plan M T H x).consumption h j - M.floor h (T.shock j)) := by
    simp only [mul_sub]
    exact (c_sum_price M T H sol x h).sub (state_sum M T H sol x (M.floor h) (fun s => (M.floor_pos h s).le))
  exact balance_value M T (A_nonneg M T H x h) (A_sum M T H sol x h) sf
    (A_balance M T H sol x h) n

theorem inner (sol : Consistent M H) (x : ℝ) :
    InnerConfiguration M T (nodeQ M T (plan M T H x) T.root) (plan M T H x) := by
  refine ⟨fun h => q_pos M T H x h _, p_pos M T H x, fun h n => c_pos M _ _ _,
    fun n => c_sum M _ _,state_sum M T H sol x M.resources (resources_nonneg M),?_,?_,?_⟩
  · intro h n
    rw [wealth_eq M T H sol]
    exact A_nonneg M T H _ _ _
  · intro h n
    unfold incomingQ
    split
    · subst n; exact le_rfl
    · exact q_drop M T H _ _ (by assumption)
  · intro h n
    rw [wealth_eq M T H sol]
    unfold incomingQ
    split
    · subst n; ring
    · rename_i hn
      rcases q_compl M T H x h hn with he | he
      · rw [he,sub_self,zero_mul]
      · rw [he,mul_zero]

def policy (x : StateSpace Bool S) : ObservationSpace Bool :=
  let k := (H x.1).L (input x.2.val)
  (fun h => c M h x.1 k,post M x.1 k)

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

end MarkovEquilibrium.Revision.Jump
