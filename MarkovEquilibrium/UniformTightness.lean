import MarkovEquilibrium.ContinuationTails
import MarkovEquilibrium.PrimitiveBounds

/-!
# Primitive compactness bounds for infinite continuation configurations

Every constant below is defined from endowments, CRRA exponents, and the
common discount factor, apart from the lower/upper bounds on incoming
multipliers. The present-value tightness and coordinate bounds are conclusions
about concrete inner configurations, not additional economic hypotheses.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace MarkovEquilibrium.UniformTightness
open Model Continuation ContinuationAccounting ContinuationTails PrimitiveBounds Classical

variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable (M : Economy H S) (T : EventTree M J)

def slackFloor : ℝ := 1 / (1 + ∑ s, (M.slack s)⁻¹)

theorem slackFloor_pos : 0 < slackFloor M := by
  have hs : 0 ≤ ∑ s, (M.slack s)⁻¹ :=
    Finset.sum_nonneg (fun s _ => (inv_pos.mpr (M.pledgeable_sum_pos s)).le)
  unfold slackFloor
  positivity

theorem slackFloor_le (s : S) : slackFloor M ≤ M.slack s := by
  have hs : 0 ≤ ∑ s, (M.slack s)⁻¹ :=
    Finset.sum_nonneg (fun s _ => (inv_pos.mpr (M.pledgeable_sum_pos s)).le)
  have ht : (M.slack s)⁻¹ ≤ ∑ t, (M.slack t)⁻¹ :=
    Finset.single_le_sum (fun t (_ : t ∈ Finset.univ) =>
      (inv_pos.mpr (M.pledgeable_sum_pos t)).le) (Finset.mem_univ s)
  unfold slackFloor
  apply (div_le_iff₀ (show 0 < 1 + ∑ s, (M.slack s)⁻¹ by linarith)).mpr
  have hm := mul_le_mul_of_nonneg_left ht (M.pledgeable_sum_pos s).le
  change M.slack s * (M.slack s)⁻¹ ≤ M.slack s * ∑ t, (M.slack t)⁻¹ at hm
  rw [mul_inv_cancel₀ (show M.slack s ≠ 0 from (M.pledgeable_sum_pos s).ne')] at hm
  nlinarith [M.pledgeable_sum_pos s]

def dividendCap : ℝ := 1 + ∑ h, wealthCap M h

theorem dividendCap_pos : 0 < dividendCap M := by
  have hs : 0 ≤ ∑ h, wealthCap M h :=
    Finset.sum_nonneg (fun h _ => (wealthCap_pos M h).le)
  unfold dividendCap
  linarith

def marginalCap : ℝ :=
  1 + ∑ h, (1 + ∑ s, M.taste h s) * (uniformConsumptionFloor M h) ^ (-M.gamma h)

theorem tasteBound_pos (h : H) : 0 < 1 + ∑ s, M.taste h s := by
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun s _ => (M.taste_pos h s).le)
  linarith

theorem marginalCap_pos : 0 < marginalCap M := by
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun h _ => (mul_pos (tasteBound_pos M h)
    (Real.rpow_pos_of_pos (uniformConsumptionFloor_pos M h) (-M.gamma h))).le)
  unfold marginalCap
  linarith

theorem marginal_le_cap (h : H) (s : S) :
    M.taste h s * (uniformConsumptionFloor M h) ^ (-M.gamma h) ≤ marginalCap M := by
  have hs := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => (mul_pos (tasteBound_pos M i)
    (Real.rpow_pos_of_pos (uniformConsumptionFloor_pos M i) (-M.gamma i))).le)
    (Finset.mem_univ h)
  have ht := Finset.single_le_sum (fun t (_ : t ∈ Finset.univ) => (M.taste_pos h t).le)
    (Finset.mem_univ s)
  apply le_trans (b := (1 + ∑ i, M.taste h i) * (uniformConsumptionFloor M h) ^ (-M.gamma h))
  · exact mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_pos_of_pos (uniformConsumptionFloor_pos M h) _).le
  unfold marginalCap
  linarith

def rootPriceCap (m : ℝ) : ℝ := marginalCap M / m

def contractionRatio : ℝ := 1 - slackFloor M / dividendCap M

variable {M T} {μ : H → ℝ} {z : AllocationPrices H J}

theorem inner_dividend_bound (hz : InnerConfiguration M T μ z) (n : J) :
    dividendValue M T z.price n ≤ dividendCap M * z.price n := by
  rw [← sum_wealth_eq_dividendValue M T hz n]
  calc
    (∑ h, infiniteWealth M T h z.price (z.consumption h) n) ≤
        ∑ h, z.price n * wealthCap M h :=
      Finset.sum_le_sum (fun h _ => inner_wealth_price_bound hz h n)
    _ = z.price n * ∑ h, wealthCap M h := by rw [Finset.mul_sum]
    _ ≤ dividendCap M * z.price n := by
      unfold dividendCap
      nlinarith [hz.price_pos n]

theorem inner_ratio_range (hz : InnerConfiguration M T μ z) :
    0 ≤ contractionRatio M ∧ contractionRatio M < 1 :=
  dividend_contraction_ratio M T hz (slackFloor_pos M) (dividendCap_pos M)
    (slackFloor_le M) (inner_dividend_bound hz)

/-- At least one household has strictly positive root wealth, so its root
multiplier does not fall. This pins down a primitive upper root-price bound. -/
theorem inner_root_price_bound (hz : InnerConfiguration M T μ z) {m : ℝ}
    (hm : 0 < m) (hμ : ∀ h, m ≤ μ h) : z.price T.root ≤ rootPriceCap M m := by
  have hV : 0 < dividendValue M T z.price T.root :=
    (mul_pos (slackFloor_pos M) (hz.price_pos T.root)).trans_le
      (dividendValue_lower M T hz (slackFloor_le M) T.root)
  have hsum : 0 < ∑ h, infiniteWealth M T h z.price (z.consumption h) T.root := by
    rwa [sum_wealth_eq_dividendValue M T hz T.root]
  obtain ⟨h, _, hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum.ne'
  have hcomp : (μ h - nodeQ M T z T.root h) *
      infiniteWealth M T h z.price (z.consumption h) T.root = 0 := by
    simpa only [incomingQ, if_pos rfl] using hz.complementarity h T.root
  have hμq : μ h = nodeQ M T z T.root h :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcomp).resolve_right hh)
  have hstation : M.taste h (T.shock T.root) * (z.consumption h T.root) ^ (-M.gamma h) = μ h * z.price T.root := by
    have heq : M.taste h (T.shock T.root) * (z.consumption h T.root) ^ (-M.gamma h) / z.price T.root = μ h := by
      simpa only [nodeQ, utilityWeight, discountProbability, T.depth_root, T.probability_root,
        pow_zero, one_mul] using hμq.symm
    exact (div_eq_iff (hz.price_pos T.root).ne').mp heq
  apply (le_div_iff₀ hm).mpr
  calc
    z.price T.root * m ≤ z.price T.root * μ h :=
      mul_le_mul_of_nonneg_left (hμ h) (hz.price_pos T.root).le
    _ = M.taste h (T.shock T.root) * (z.consumption h T.root) ^ (-M.gamma h) := by rw [hstation]; ring
    _ ≤ M.taste h (T.shock T.root) * (uniformConsumptionFloor M h) ^ (-M.gamma h) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (uniformConsumptionFloor_pos M h)
        (inner_consumption_uniform_lower hz h T.root) (by linarith [M.gamma_pos h])) (M.taste_pos h _).le
    _ ≤ marginalCap M := marginal_le_cap M h _

/-- The parent inequalities telescope to the incoming multiplier at the
root. -/
theorem inner_nodeQ_le_mu (hz : InnerConfiguration M T μ z) (h : H) (n : J) :
    nodeQ M T z n h ≤ μ h := by
  have hind : ∀ k : ℕ, ∀ v, T.depth v ≤ k → nodeQ M T z v h ≤ μ h := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have heq : v = T.root := T.depth_eq_zero v (by omega)
      subst v
      simpa only [incomingQ, if_pos rfl] using hz.multiplier_drop h T.root
    | succ k ih =>
      intro v hv
      by_cases heq : v = T.root
      · subst v
        simpa only [incomingQ, if_pos rfl] using hz.multiplier_drop h T.root
      · have hd := T.depth_parent v heq
        exact (inner_nodeQ_antitone hz h v heq).trans (ih (T.parent v) (by omega))
  exact hind (T.depth n) n le_rfl

/-- A nodewise strictly positive price lower bound follows from stationarity,
market clearing and an upper bound on incoming multipliers. -/
theorem inner_price_lower (hz : InnerConfiguration M T μ z) (h : H) {U : ℝ}
    (hU : 0 < U) (hμ : ∀ j, μ j ≤ U) (n : J) :
    utilityWeight M T h n * (resourceCap M) ^ (-M.gamma h) / U ≤ z.price n := by
  have hqc := (inner_nodeQ_le_mu hz h n).trans (hμ h)
  have hq : utilityWeight M T h n * (z.consumption h n) ^ (-M.gamma h) ≤
      U * z.price n := (div_le_iff₀ (hz.price_pos n)).mp hqc
  have hc : (resourceCap M) ^ (-M.gamma h) ≤ (z.consumption h n) ^ (-M.gamma h) :=
    Real.rpow_le_rpow_of_nonpos (hz.consumption_pos h n)
      ((hz.consumption_le_resources h n).trans (resources_le_cap M _))
      (by linarith [M.gamma_pos h])
  apply (div_le_iff₀ hU).mpr
  have hh := mul_le_mul_of_nonneg_left hc (utilityWeight_pos M T h n).le
  nlinarith


variable (M T)

/-- One common node-price cap, uniform over incoming multipliers bounded
below by `m`. -/
def priceCap (m : ℝ) : ℝ := dividendCap M * rootPriceCap M m / slackFloor M

def pvGenerationCap (m : ℝ) : ℝ := resourceCap M * priceCap M m

def pvTail (m : ℝ) (K : ℕ) : ℝ :=
  pvGenerationCap M m * contractionRatio M ^ K / (1 - contractionRatio M)

theorem priceCap_pos {m : ℝ} (hm : 0 < m) : 0 < priceCap M m :=
  div_pos (mul_pos (dividendCap_pos M) (div_pos (marginalCap_pos M) hm)) (slackFloor_pos M)

theorem pvGenerationCap_pos {m : ℝ} (hm : 0 < m) : 0 < pvGenerationCap M m :=
  mul_pos (resourceCap_pos M) (priceCap_pos M hm)

/-- The contraction ratio is between zero and one using primitives alone;
it does not require assuming that a continuation exists. -/
theorem contractionRatio_range : 0 ≤ contractionRatio M ∧ contractionRatio M < 1 := by
  have hs : 0 ≤ ∑ s, (M.slack s)⁻¹ :=
    Finset.sum_nonneg (fun s _ => (inv_pos.mpr (M.pledgeable_sum_pos s)).le)
  have hδone : slackFloor M ≤ 1 := by
    unfold slackFloor
    apply (div_le_one (show 0 < 1 + ∑ s, (M.slack s)⁻¹ by linarith)).mpr
    linarith
  have hw : 0 ≤ ∑ h, wealthCap M h :=
    Finset.sum_nonneg (fun h _ => (wealthCap_pos M h).le)
  have hB : 1 ≤ dividendCap M := by unfold dividendCap; linarith
  unfold contractionRatio
  exact ⟨sub_nonneg.mpr ((div_le_one (dividendCap_pos M)).mpr (hδone.trans hB)),
    sub_lt_self _ (div_pos (slackFloor_pos M) (dividendCap_pos M))⟩

theorem pvTail_tendsto (m : ℝ) : Tendsto (pvTail M m) atTop (𝓝 0) := by
  have hρ := contractionRatio_range M
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1 hρ.2).const_mul
    (pvGenerationCap M m)).div_const (1 - contractionRatio M)
  simpa only [pvTail, mul_zero, zero_div] using h

variable {M T}

theorem inner_root_dividend_bound (hz : InnerConfiguration M T μ z) {m : ℝ}
    (hm : 0 < m) (hμ : ∀ h, m ≤ μ h) :
    dividendValue M T z.price T.root ≤ dividendCap M * rootPriceCap M m :=
  (inner_dividend_bound hz T.root).trans
    (mul_le_mul_of_nonneg_left (inner_root_price_bound hz hm hμ) (dividendCap_pos M).le)

theorem inner_generation_price_bound (hz : InnerConfiguration M T μ z) {m : ℝ}
    (hm : 0 < m) (hμ : ∀ h, m ≤ μ h) (k : ℕ) :
    (∑ n ∈ TreeProbability.generation M T T.root k, z.price n) ≤
      priceCap M m * contractionRatio M ^ k := by
  have hρ := contractionRatio_range M
  have hgen := generation_price_bound M T hz (slackFloor_pos M) (dividendCap_pos M)
    (slackFloor_le M) (inner_dividend_bound hz) T.root k
  calc
    (∑ n ∈ TreeProbability.generation M T T.root k, z.price n) ≤
        contractionRatio M ^ k * dividendValue M T z.price T.root / slackFloor M := hgen
    _ ≤ contractionRatio M ^ k * (dividendCap M * rootPriceCap M m) / slackFloor M :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (inner_root_dividend_bound hz hm hμ) (pow_nonneg hρ.1 _))
        (slackFloor_pos M).le
    _ = priceCap M m * contractionRatio M ^ k := by unfold priceCap; ring

theorem inner_price_upper (hz : InnerConfiguration M T μ z) {m : ℝ}
    (hm : 0 < m) (hμ : ∀ h, m ≤ μ h) (n : J) : z.price n ≤ priceCap M m := by
  have hρ := contractionRatio_range M
  calc
    z.price n ≤ ∑ v ∈ TreeProbability.generation M T T.root (T.depth n), z.price v :=
      Finset.single_le_sum (fun v _ => (hz.price_pos v).le) (mem_root_generation M T n)
    _ ≤ priceCap M m * contractionRatio M ^ T.depth n :=
      inner_generation_price_bound hz hm hμ (T.depth n)
    _ ≤ priceCap M m * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hρ.1 hρ.2.le) (priceCap_pos M hm).le
    _ = priceCap M m := mul_one _

theorem inner_generation_pv_bound (hz : InnerConfiguration M T μ z) {m : ℝ}
    (hm : 0 < m) (hμ : ∀ h, m ≤ μ h) (k : ℕ) :
    (∑ n ∈ TreeProbability.generation M T T.root k,
      z.price n * M.resources (T.shock n)) ≤
      pvGenerationCap M m * contractionRatio M ^ k := by
  calc
    (∑ n ∈ TreeProbability.generation M T T.root k,
        z.price n * M.resources (T.shock n)) ≤
        ∑ n ∈ TreeProbability.generation M T T.root k, resourceCap M * z.price n := by
      apply Finset.sum_le_sum
      intro n _
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left (resources_le_cap M (T.shock n)) (hz.price_pos n).le
    _ = resourceCap M * ∑ n ∈ TreeProbability.generation M T T.root k, z.price n := by
      rw [Finset.mul_sum]
    _ ≤ resourceCap M * (priceCap M m * contractionRatio M ^ k) :=
      mul_le_mul_of_nonneg_left (inner_generation_price_bound hz hm hμ k) (resourceCap_pos M).le
    _ = pvGenerationCap M m * contractionRatio M ^ k := by unfold pvGenerationCap; ring

/-- Uniform geometric PV tails are derived from the economy's primitives. -/
theorem inner_pv_tail (hz : InnerConfiguration M T μ z) {m : ℝ}
    (hm : 0 < m) (hμ : ∀ h, m ≤ μ h) (K : ℕ) :
    (∑' n : {n // n ∉ levelCutoff M T K}, z.price n * M.resources (T.shock n)) ≤
      pvTail M m K :=
  generation_mass_tail M T hz.finite_present_value
    (fun n => mul_nonneg (hz.price_pos n).le (resources_nonneg M (T.shock n)))
    (pvGenerationCap_pos M hm).le (contractionRatio_range M).1 (contractionRatio_range M).2
    (inner_generation_pv_bound hz hm hμ) K

/-- The total PV bound is the depth-zero case of the same primitive estimate. -/
theorem inner_pv_bound (hz : InnerConfiguration M T μ z) {m : ℝ}
    (hm : 0 < m) (hμ : ∀ h, m ≤ μ h) :
    (∑' n, z.price n * M.resources (T.shock n)) ≤ pvTail M m 0 := by
  have h := inner_pv_tail hz hm hμ 0
  let e : {n // n ∉ levelCutoff M T 0} ≃ J :=
    Equiv.subtypeUnivEquiv (by intro n; simp [levelCutoff])
  have heq : (∑' n : {n // n ∉ levelCutoff M T 0},
      z.price n * M.resources (T.shock n)) =
      ∑' n, z.price n * M.resources (T.shock n) :=
    e.tsum_eq (fun n => z.price n * M.resources (T.shock n))
  rwa [heq] at h


variable (M T)

/-- The whole concrete continuation graph over a positive multiplier box.
There are no additional consumption, price, or tail constraints in this set. -/
def innerGraphOnBox (m U : ℝ) : Set (Coordinates H J) :=
  {x | InnerConfiguration M T x.1 x.allocation ∧ ∀ h, m ≤ x.1 h ∧ x.1 h ≤ U}

/-- Compactness of the entire inner graph on every positive incoming-
multiplier box is derived from primitives. The quantitative constraints of
the earlier analytic lemma are all discharged by the estimates above. -/
theorem isCompact_innerGraphOnBox {m U : ℝ} (hm : 0 < m) (hU : 0 < U) :
    IsCompact (innerGraphOnBox M T m U) := by
  obtain ⟨h₀, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (M.pledgeable_sum_pos (T.shock T.root)).ne'
  let pLower : J → ℝ := fun n =>
    utilityWeight M T h₀ n * (resourceCap M) ^ (-M.gamma h₀) / U
  have hpLower : ∀ n, 0 < pLower n := fun n =>
    div_pos (mul_pos (utilityWeight_pos M T h₀ n)
      (Real.rpow_pos_of_pos (resourceCap_pos M) _)) hU
  have heq : innerGraphOnBox M T m U =
      controlledConfigurations M T (fun _ => m) (fun _ => U)
        pLower (fun _ => priceCap M m) (fun h _ => uniformConsumptionFloor M h)
        (pvTail M m 0) (levelCutoff M T) (pvTail M m) := by
    ext x
    constructor
    · rintro ⟨hx, hμ⟩
      exact ⟨hx, hμ,
        (fun n => ⟨inner_price_lower hx h₀ hU (fun h => (hμ h).2) n,
          inner_price_upper hx hm (fun h => (hμ h).1) n⟩),
        inner_consumption_uniform_lower hx,
        inner_pv_bound hx hm (fun h => (hμ h).1),
        inner_pv_tail hx hm (fun h => (hμ h).1)⟩
    · intro hx
      exact ⟨hx.1, hx.2.1⟩
  rw [heq]
  exact isCompact_controlledConfigurations M T (fun _ => m) (fun _ => U)
    pLower (fun _ => priceCap M m) (fun h _ => uniformConsumptionFloor M h)
    (pvTail M m 0) (levelCutoff M T) (pvTail M m)
    (fun _ => hm) hpLower (fun h _ => uniformConsumptionFloor_pos M h) (pvTail_tendsto M m)

/-- The concrete inner graph is closed on every positive multiplier box.
Closedness is a proved consequence of primitive estimates, not a field of an
economic bridge. -/
theorem isClosed_innerGraphOnBox {m U : ℝ} (hm : 0 < m) (hU : 0 < U) :
    IsClosed (innerGraphOnBox M T m U) :=
  (isCompact_innerGraphOnBox M T hm hU).isClosed

/-- Pointwise-limit formulation of primitive closedness, convenient for
infinite-horizon approximation arguments. All price and consumption lower
bounds and all PV tightness estimates are derived inside the proof. -/
theorem innerConfiguration_limit_from_primitives
    {m U : ℝ} (hm : 0 < m) (hU : 0 < U)
    {μ : ℕ → H → ℝ} {μ₀ : H → ℝ}
    {z : ℕ → AllocationPrices H J} {z₀ : AllocationPrices H J}
    (hz : ∀ k, InnerConfiguration M T (μ k) (z k))
    (hbox : ∀ k h, m ≤ μ k h ∧ μ k h ≤ U)
    (hμ : ∀ h, Tendsto (fun k => μ k h) atTop (𝓝 (μ₀ h)))
    (hp : ∀ n, Tendsto (fun k => (z k).price n) atTop (𝓝 (z₀.price n)))
    (hc : ∀ h n, Tendsto (fun k => (z k).consumption h n) atTop (𝓝 (z₀.consumption h n))) :
    InnerConfiguration M T μ₀ z₀ := by
  obtain ⟨h₀, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (M.pledgeable_sum_pos (T.shock T.root)).ne'
  apply innerConfiguration_limit_of_lower_bounds hz hμ hp hc
    (μLower := fun _ => m)
    (pLower := fun n => utilityWeight M T h₀ n * (resourceCap M) ^ (-M.gamma h₀) / U)
    (cLower := fun h _ => uniformConsumptionFloor M h)
    (B := pvTail M m 0)
  · exact fun _ => hm
  · exact fun k h => (hbox k h).1
  · exact fun n => div_pos
      (mul_pos (utilityWeight_pos M T h₀ n)
        (Real.rpow_pos_of_pos (resourceCap_pos M) _)) hU
  · exact fun k n => inner_price_lower (hz k) h₀ hU (fun h => (hbox k h).2) n
  · exact fun h _ => uniformConsumptionFloor_pos M h
  · exact fun k => inner_consumption_uniform_lower (hz k)
  · exact fun k => inner_pv_bound (hz k) hm (fun h => (hbox k h).1)
  · intro ε hε
    obtain ⟨K, hK⟩ := ((tendsto_order.mp (pvTail_tendsto M m)).2 ε hε).exists
    exact ⟨levelCutoff M T K, fun k =>
      (inner_pv_tail (hz k) hm (fun h => (hbox k h).1) K).trans hK.le⟩

end MarkovEquilibrium.UniformTightness
