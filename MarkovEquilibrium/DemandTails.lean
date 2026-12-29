import MarkovEquilibrium.DemandEstimates

/-! # Generation and tail bounds for padded finite markets -/

noncomputable section
open scoped BigOperators
open Classical Filter Topology
namespace MarkovEquilibrium.FiniteLimit
open Model FinitePrimitives FiniteTruncation Continuation TreeProbability
open ContinuationAccounting ContinuationTails PrimitiveBounds UniformTightness

variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable {M : Economy H S} {T : EventTree M J}
variable {K : ℕ} {μ : H → ℝ} {z : AllocationPrices H J}

namespace Cut

theorem dividend_identity (hz : Cut M T K μ z) (v : J) :
    (∑ h, infiniteWealth M T h z.price (z.consumption h) v) = dividendValue M T z.price v := by
  unfold infiniteWealth dividendValue subtreeFlow
  have hs : ∀ h ∈ (Finset.univ : Finset H), Summable (fun n =>
      if T.toRootedTree.Ancestor v n then
        z.price n * (z.consumption h n - M.floor h (T.shock n)) else 0) :=
    fun h _ => subtreeFlow_summable M T (hz.finite_support
      (fun n => z.consumption h n - M.floor h (T.shock n))) v
  rw [← Summable.tsum_finsetSum hs]
  apply tsum_congr
  intro n
  by_cases ha : T.toRootedTree.Ancestor v n
  · simp only [if_pos ha]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hz.clearing]
    congr 1
    exact resources_sub_floor_sum M (T.shock n)
  · simp only [if_neg ha, Finset.sum_const_zero]

theorem dividend_lower (hz : Cut M T K μ z) (v : J) :
    slackFloor M * z.price v ≤ dividendValue M T z.price v := by
  have hsplit : dividendValue M T z.price v = z.price v * M.slack (T.shock v) +
      ∑ m ∈ T.children v, dividendValue M T z.price m :=
    subtreeFlow_split M T (hz.finite_support (fun n => M.slack (T.shock n))) v
  have hn : ∀ m, 0 ≤ dividendValue M T z.price m := by
    intro m
    rw [← hz.dividend_identity]
    exact Finset.sum_nonneg fun h _ => hz.wealth_nonneg h m
  rw [hsplit, mul_comm]
  exact (mul_le_mul_of_nonneg_left (slackFloor_le M _) (hz.price_nonneg v)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun m _ => hn m))

theorem dividend_upper (hz : Cut M T K μ z) (n : J) :
    dividendValue M T z.price n ≤ dividendCap M * z.price n := by
  rw [← hz.dividend_identity n]
  calc
    (∑ h, infiniteWealth M T h z.price (z.consumption h) n) ≤
        ∑ h, z.price n * wealthCap M h :=
      Finset.sum_le_sum (fun h _ => hz.wealth_bound h n)
    _ = z.price n * ∑ h, wealthCap M h := by rw [Finset.mul_sum]
    _ ≤ dividendCap M * z.price n := by
      unfold dividendCap
      nlinarith [hz.price_nonneg n]

theorem dividend_contract (hz : Cut M T K μ z) (v : J) :
    (∑ m ∈ T.children v, dividendValue M T z.price m) ≤
      contractionRatio M * dividendValue M T z.price v := by
  have hsplit : dividendValue M T z.price v = z.price v * M.slack (T.shock v) +
      ∑ m ∈ T.children v, dividendValue M T z.price m :=
    subtreeFlow_split M T (hz.finite_support (fun n => M.slack (T.shock n))) v
  have hmul := mul_le_mul_of_nonneg_left (slackFloor_le M (T.shock v)) (hz.price_nonneg v)
  have hupper := mul_le_mul_of_nonneg_left (hz.dividend_upper v) (slackFloor_pos M).le
  have hden : slackFloor M / dividendCap M * dividendValue M T z.price v ≤
      slackFloor M * z.price v := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (dividendCap_pos M)).mpr
    nlinarith
  unfold contractionRatio
  linarith

theorem root_stationary_bound (hz : Cut M T K μ z) (h : H)
    (hfree : μ h = nodeQ M T z T.root h) : z.price T.root * μ h ≤ marginalCap M := by
  have hp := hz.price_pos T.root (by simp [T.depth_root])
  have hstation : M.taste h (T.shock T.root) * (z.consumption h T.root) ^ (-M.gamma h) =
      μ h * z.price T.root := by
    have heq : M.taste h (T.shock T.root) * (z.consumption h T.root) ^ (-M.gamma h) /
        z.price T.root = μ h := by
      simpa only [nodeQ, utilityWeight, discountProbability, T.depth_root, T.probability_root,
        pow_zero, one_mul] using hfree.symm
    exact (div_eq_iff hp.ne').mp heq
  calc
    z.price T.root * μ h = M.taste h (T.shock T.root) *
        (z.consumption h T.root) ^ (-M.gamma h) := by rw [hstation]; ring
    _ ≤ M.taste h (T.shock T.root) * (uniformConsumptionFloor M h) ^ (-M.gamma h) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (uniformConsumptionFloor_pos M h)
        (hz.consumption_floor h T.root (by simp [T.depth_root]))
        (neg_nonpos.mpr (M.gamma_pos h).le)) (M.taste_pos h _).le
    _ ≤ marginalCap M := marginal_le_cap M h _

theorem root_price_bound (hz : Cut M T K μ z) {m : ℝ}
    (hm : 0 < m) (hμ : ∀ h, m ≤ μ h) : z.price T.root ≤ rootPriceCap M m := by
  have hV : 0 < dividendValue M T z.price T.root :=
    (mul_pos (slackFloor_pos M) (hz.price_pos T.root (by simp [T.depth_root]))).trans_le
      (hz.dividend_lower T.root)
  rw [← hz.dividend_identity] at hV
  obtain ⟨h, _, hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hV.ne'
  have hcomp : (μ h - nodeQ M T z T.root h) *
      infiniteWealth M T h z.price (z.consumption h) T.root = 0 := by
    simpa only [incomingQ, if_pos rfl] using hz.complementarity h T.root
  have hμq : μ h = nodeQ M T z T.root h :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcomp).resolve_right hh)
  exact (le_div_iff₀ hm).mpr ((mul_le_mul_of_nonneg_left (hμ h)
    (hz.price_nonneg _)).trans (hz.root_stationary_bound h hμq))

theorem generation_price (hz : Cut M T K μ z) (k : ℕ) :
    (∑ n ∈ generation M T T.root k, z.price n) ≤
      contractionRatio M ^ k * dividendValue M T z.price T.root / slackFloor M := by
  have hV := generation_value_contraction M T (dividendValue M T z.price)
    (contractionRatio_range M).1 hz.dividend_contract T.root k
  apply (le_div_iff₀ (slackFloor_pos M)).mpr
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum (fun n _ => ?_)).trans hV
  simpa only [mul_comm] using hz.dividend_lower n

variable {kmax : ℕ}

theorem cut_root_dividend_bound (hz : Cut M T kmax μ z) {m : ℝ}
    (hm : 0 < m) (hμ : ∀ h, m ≤ μ h) :
    dividendValue M T z.price T.root ≤ dividendCap M * rootPriceCap M m :=
  (dividend_upper hz T.root).trans
    (mul_le_mul_of_nonneg_left (root_price_bound hz hm hμ) (dividendCap_pos M).le)

theorem cut_generation_price_bound (hz : Cut M T kmax μ z) {m : ℝ}
    (hm : 0 < m) (hμ : ∀ h, m ≤ μ h) (k : ℕ) :
    (∑ n ∈ TreeProbability.generation M T T.root k, z.price n) ≤
      priceCap M m * contractionRatio M ^ k := by
  have hρ := contractionRatio_range M
  have hgen := hz.generation_price k
  calc
    (∑ n ∈ TreeProbability.generation M T T.root k, z.price n) ≤
        contractionRatio M ^ k * dividendValue M T z.price T.root / slackFloor M := hgen
    _ ≤ contractionRatio M ^ k * (dividendCap M * rootPriceCap M m) / slackFloor M :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (cut_root_dividend_bound hz hm hμ) (pow_nonneg hρ.1 _))
        (slackFloor_pos M).le
    _ = priceCap M m * contractionRatio M ^ k := by unfold priceCap; ring

theorem cut_price_upper (hz : Cut M T kmax μ z) {m : ℝ}
    (hm : 0 < m) (hμ : ∀ h, m ≤ μ h) (n : J) : z.price n ≤ priceCap M m := by
  have hρ := contractionRatio_range M
  calc
    z.price n ≤ ∑ v ∈ TreeProbability.generation M T T.root (T.depth n), z.price v :=
      Finset.single_le_sum (fun v _ => (hz.price_nonneg v)) (mem_root_generation M T n)
    _ ≤ priceCap M m * contractionRatio M ^ T.depth n :=
      cut_generation_price_bound hz hm hμ (T.depth n)
    _ ≤ priceCap M m * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hρ.1 hρ.2.le) (priceCap_pos M hm).le
    _ = priceCap M m := mul_one _

theorem cut_generation_pv_bound (hz : Cut M T kmax μ z) {m : ℝ}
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
        mul_le_mul_of_nonneg_left (resources_le_cap M (T.shock n)) (hz.price_nonneg n)
    _ = resourceCap M * ∑ n ∈ TreeProbability.generation M T T.root k, z.price n := by
      rw [Finset.mul_sum]
    _ ≤ resourceCap M * (priceCap M m * contractionRatio M ^ k) :=
      mul_le_mul_of_nonneg_left (cut_generation_price_bound hz hm hμ k) (resourceCap_pos M).le
    _ = pvGenerationCap M m * contractionRatio M ^ k := by unfold pvGenerationCap; ring

/-- Uniform geometric PV tails are derived from the economy's primitives. -/
theorem cut_pv_tail (hz : Cut M T kmax μ z) {m : ℝ}
    (hm : 0 < m) (hμ : ∀ h, m ≤ μ h) (K : ℕ) :
    (∑' n : {n // n ∉ levelCutoff M T K}, z.price n * M.resources (T.shock n)) ≤
      pvTail M m K :=
  generation_mass_tail M T hz.finite_present_value
    (fun n => mul_nonneg (hz.price_nonneg n) (resources_nonneg M (T.shock n)))
    (pvGenerationCap_pos M hm).le (contractionRatio_range M).1 (contractionRatio_range M).2
    (cut_generation_pv_bound hz hm hμ) K

/-- The total PV bound is the depth-zero case of the same primitive estimate. -/
theorem cut_pv_bound (hz : Cut M T kmax μ z) {m : ℝ}
    (hm : 0 < m) (hμ : ∀ h, m ≤ μ h) :
    (∑' n, z.price n * M.resources (T.shock n)) ≤ pvTail M m 0 := by
  have h := cut_pv_tail hz hm hμ 0
  let e : {n // n ∉ levelCutoff M T 0} ≃ J :=
    Equiv.subtypeUnivEquiv (by intro n; simp [levelCutoff])
  have heq : (∑' n : {n // n ∉ levelCutoff M T 0},
      z.price n * M.resources (T.shock n)) =
      ∑' n, z.price n * M.resources (T.shock n) :=
    e.tsum_eq (fun n => z.price n * M.resources (T.shock n))
  rwa [heq] at h


end Cut
end MarkovEquilibrium.FiniteLimit
