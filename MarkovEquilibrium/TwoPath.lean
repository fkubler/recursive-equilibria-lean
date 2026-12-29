import MarkovEquilibrium.TwoPV
import MarkovEquilibrium.TwoFactors
import MarkovEquilibrium.Sufficiency

/-! The two-household equilibrium path. We label households by false and true.
The scalar recursion constructs prices on every event tree. Its complementary
products and wealth recursion are derived from the selected stationary bands. -/
noncomputable section
namespace MarkovEquilibrium.TwoPath
open Set Classical Model TwoAcyclic TwoPV TreeProbability Continuation
variable {S J : Type*} [Fintype S]
variable (M : Economy Bool S) (T : EventTree M J) (H : S → Band)

def econ : TwoSharing.Economy S where
  γ₁ := M.gamma false
  γ₂ := M.gamma true
  θ₁ := M.taste false
  θ₂ := M.taste true
  e₁ := M.floor false
  e₂ := M.floor true
  E := M.resources
  β := M.beta
  P := M.transition
  hg₁ := M.gamma_pos false
  hg₂ := M.gamma_pos true
  ht₁ := M.taste_pos false
  ht₂ := M.taste_pos true
  he₁ := M.floor_pos false
  he₂ := M.floor_pos true
  slack := by
    intro s
    have h := M.pledgeable_sum_pos s
    rw [Fintype.sum_bool] at h
    rw [Economy.resources,Fintype.sum_bool,Economy.endowment,Economy.endowment]
    linarith
  hβ := M.beta_pos
  hβ' := M.beta_lt_one
  hp := M.transition_nonneg

def c (h : Bool) (s : S) := if h then (econ M).c₂ s else (econ M).c₁ s
def m (h : Bool) (s : S) (x : ℝ) := M.taste h s * (c M h s x)^(-M.gamma h)
def val (h : Bool) (s : S) := if h then (H s).H₂ else (H s).H₁

lemma c_pos (h : Bool) (s : S) (x : ℝ) : 0 < c M h s x := by
  cases h
  · exact (econ M).pos₁ s x
  · exact (econ M).pos₂ s x

lemma c_sum (s : S) (x : ℝ) : ∑ h, c M h s x = M.resources s := by
  rw [Fintype.sum_bool,add_comm]
  exact (econ M).clear s x

lemma c_cont (h : Bool) (s : S) : Continuous (c M h s) := by
  cases h
  · exact (econ M).cont₁ s
  · exact (econ M).cont₂ s

lemma m_pos (h : Bool) (s : S) (x : ℝ) : 0 < m M h s x :=
  mul_pos (M.taste_pos _ _) (Real.rpow_pos_of_pos (c_pos M h s x) _)

lemma m_cont (h : Bool) (s : S) : Continuous (m M h s) :=
  continuous_const.mul ((c_cont M h s).rpow_const (fun k => Or.inl (c_pos M h s k).ne'))

lemma m_ratio (s : S) (x : ℝ) : m M false s x = Real.exp (-x)*m M true s x :=
  (econ M).m_ratio s x

omit [Fintype S] in
lemma val_nonneg (h : Bool) (s : S) (x : ℝ) : 0 ≤ val H h s x := by
  cases h
  · exact (H s).pos₁ x
  · exact (H s).pos₂ x

omit [Fintype S] in
lemma val_cont (h : Bool) (s : S) : Continuous (val H h s) := by
  cases h
  · exact (H s).cont₁
  · exact (H s).cont₂

omit [Fintype S] in
lemma val_fixed (h : Bool) (s : S) (x : ℝ) : val H h s ((H s).L x) = val H h s x := by
  cases h
  · exact (H s).fixed₁ x
  · exact (H s).fixed₂ x

lemma continuation_eq (sol : ∀ s, (econ M).data.Solves s H) (h : Bool) (s : S) (x : ℝ)
    (hx : (H s).L x = x) :
    val H h s x = m M h s x * (c M h s x - M.floor h s) +
      M.beta * ∑ t, M.transition s t * val H h t x := by
  cases h
  · have e := (sol s).1 x
    rw [hx] at e
    exact e
  · have e := (sol s).2 x
    rw [hx] at e
    exact e

def ratio (s t : S) (x y : ℝ) :=
  max (m M false t y / m M false s x) (m M true t y / m M true s x)

lemma ratio_pos (s t : S) (x y : ℝ) : 0 < ratio M s t x y :=
  (div_pos (m_pos M false _ _) (m_pos M false _ _)).trans_le (le_max_left _ _)

lemma ratio_bound (h : Bool) (s t : S) (x y : ℝ) :
    m M h t y / m M h s x ≤ ratio M s t x y := by
  cases h
  · exact le_max_left _ _
  · exact le_max_right _ _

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
  apply clamp_fixed
  rw [K]
  exact clamp_mem (H _).lt.le _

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

lemma K_cont (n : J) : Continuous (fun x => K M T H x n) := by
  by_cases hn : n = T.root
  · simp_rw [hn,K_root]
    exact (H _).continuous
  · simp_rw [K_edge M T H _ hn]
    exact (H _).continuous.comp (K_cont (T.parent n))
termination_by T.depth n
decreasing_by have := T.depth_parent n hn; omega

lemma raw_cont (n : J) : Continuous (fun x => raw M T H x n) := by
  by_cases hn : n = T.root
  · simp_rw [hn,raw_root]
    exact continuous_const
  · simp_rw [raw_edge M T H _ hn]
    apply (raw_cont (T.parent n)).mul
    exact Continuous.max
      (((m_cont M false _).comp (K_cont M T H n)).div
        ((m_cont M false _).comp (K_cont M T H (T.parent n))) (fun x => (m_pos M _ _ _).ne'))
      (((m_cont M true _).comp (K_cont M T H n)).div
        ((m_cont M true _).comp (K_cont M T H (T.parent n))) (fun x => (m_pos M _ _ _).ne'))
termination_by T.depth n
decreasing_by have := T.depth_parent n hn; omega

def plan (x : ℝ) : AllocationPrices Bool J where
  price := fun n => discountProbability M T n * raw M T H x n
  consumption := fun h n => c M h (T.shock n) (K M T H x n)

def A (x : ℝ) (h : Bool) (n : J) :=
  (plan M T H x).price n / m M h (T.shock n) (K M T H x n) * val H h (T.shock n) (K M T H x n)

lemma p_pos (x : ℝ) (n : J) : 0 < (plan M T H x).price n :=
  mul_pos (discountProbability_pos M T n) (raw_pos M T H x n)
lemma p_cont (n : J) : Continuous (fun x => (plan M T H x).price n) :=
  continuous_const.mul (raw_cont M T H n)
lemma A_nonneg (x : ℝ) (h : Bool) (n : J) : 0 ≤ A M T H x h n :=
  mul_nonneg (div_pos (p_pos M T H x n) (m_pos M _ _ _)).le (val_nonneg H h _ _)
lemma A_cont (h : Bool) (n : J) : Continuous (fun x => A M T H x h n) :=
  ((p_cont M T H n).div ((m_cont M h _).comp (K_cont M T H n))
    (fun _ => (m_pos M _ _ _).ne')).mul ((val_cont H h _).comp (K_cont M T H n))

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

theorem A_balance (sol : ∀ s, (econ M).data.Solves s H) (x : ℝ) (h : Bool) (n : J) :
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

theorem total_balance (sol : ∀ s, (econ M).data.Solves s H) (x : ℝ) (n : J) :
    (∑ h, A M T H x h n) = (plan M T H x).price n * M.slack (T.shock n) +
      ∑ j ∈ T.children n, ∑ h, A M T H x h j := by
  conv_lhs => arg 2; ext h; rw [A_balance M T H sol]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_comm (s := Finset.univ) (t := T.children n)]
  have he : (∑ h, (plan M T H x).consumption h n) = M.resources (T.shock n) := c_sum M _ _
  rw [he,ContinuationAccounting.resources_sub_floor_sum]

theorem p_sum (sol : ∀ s, (econ M).data.Solves s H) (x : ℝ) :
    Summable (plan M T H x).price := by
  have hd := summable_balance M T
    (fun n => Finset.sum_nonneg fun h _ => A_nonneg M T H x h n)
    (fun n => (mul_pos (p_pos M T H x n) (M.pledgeable_sum_pos (T.shock n))).le)
    (total_balance M T H sol x)
  apply Summable.of_nonneg_of_le (fun n => (p_pos M T H x n).le) _ (hd.div_const (UniformTightness.slackFloor M))
  intro n
  exact (le_div_iff₀ (UniformTightness.slackFloor_pos M)).mpr
    (mul_le_mul_of_nonneg_left (UniformTightness.slackFloor_le M _) (p_pos M T H x n).le)

theorem state_sum (sol : ∀ s, (econ M).data.Solves s H) (x : ℝ) (g : S → ℝ)
    (hg : ∀ s, 0 ≤ g s) :
    Summable (fun n => (plan M T H x).price n * g (T.shock n)) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (p_pos M T H x n).le (hg _)) _
    ((p_sum M T H sol x).mul_right (∑ s, g s))
  exact fun n => mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := g)
    (fun s _ => hg s) (Finset.mem_univ _)) (p_pos M T H x n).le

theorem A_sum (sol : ∀ s, (econ M).data.Solves s H) (x : ℝ) (h : Bool) :
    Summable (A M T H x h) := by
  let f : S → ℝ → ℝ := fun s y => val H h s y / m M h s y
  have hmax : ∀ s, ∃ y ∈ Icc (H s).a (H s).b, IsMaxOn (f s) (Icc (H s).a (H s).b) y :=
    fun s => isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (H s).lt.le)
      ((val_cont H h s).div (m_cont M h s) (fun y => (m_pos M _ _ _).ne')).continuousOn
  choose y _ hy using hmax
  have hs := state_sum M T H sol x (fun s => f s (y s))
    (fun s => div_nonneg (val_nonneg _ _ _ _) (m_pos M _ _ _).le)
  apply Summable.of_nonneg_of_le (A_nonneg M T H x h) _ hs
  intro n
  have hi : K M T H x n ∈ Icc (H (T.shock n)).a (H (T.shock n)).b := by
    rw [K]
    exact clamp_mem (H _).lt.le _
  rw [A,div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hy _ hi) (p_pos M T H x n).le

theorem c_sum_price (sol : ∀ s, (econ M).data.Solves s H) (x : ℝ) (h : Bool) :
    Summable fun n => (plan M T H x).price n * (plan M T H x).consumption h n := by
  apply Summable.of_nonneg_of_le (fun n => (mul_pos (p_pos M T H x n) (c_pos M h _ _)).le) _
    (state_sum M T H sol x M.resources (resources_nonneg M))
  intro n
  apply mul_le_mul_of_nonneg_left _ (p_pos M T H x n).le
  rw [← c_sum M (T.shock n) (K M T H x n)]
  exact Finset.single_le_sum (fun j _ => (c_pos M j _ _).le) (Finset.mem_univ h)

theorem wealth_eq (sol : ∀ s, (econ M).data.Solves s H) (x : ℝ) (h : Bool) (n : J) :
    infiniteWealth M T h (plan M T H x).price ((plan M T H x).consumption h) n = A M T H x h n := by
  have sf : Summable fun j => (plan M T H x).price j *
      ((plan M T H x).consumption h j - M.floor h (T.shock j)) := by
    simp only [mul_sub]
    exact (c_sum_price M T H sol x h).sub (state_sum M T H sol x (M.floor h) (fun s => (M.floor_pos h s).le))
  exact balance_value M T (A_nonneg M T H x h) (A_sum M T H sol x h) sf
    (A_balance M T H sol x h) n

theorem inner (sol : ∀ s, (econ M).data.Solves s H) (x : ℝ) :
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

end MarkovEquilibrium.TwoPath
