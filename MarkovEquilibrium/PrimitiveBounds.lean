import MarkovEquilibrium.Continuation
import MarkovEquilibrium.InfiniteAdjoint
import MarkovEquilibrium.TreeProbability

/-! # Uniform continuation estimates from the economic primitives -/

noncomputable section
open scoped BigOperators
open Classical

namespace MarkovEquilibrium.PrimitiveBounds
open Model Continuation TreeProbability

variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable (M : Economy H S) (T : EventTree M J)

def resourceCap : ℝ := 1 + ∑ s, M.resources s

theorem resourceCap_pos : 0 < resourceCap M := by
  have hs := Finset.sum_nonneg (fun s (_ : s ∈ Finset.univ) => resources_nonneg M s)
  unfold resourceCap
  linarith

theorem resources_le_cap (s : S) : M.resources s ≤ resourceCap M := by
  have hs := Finset.single_le_sum (fun s (_ : s ∈ Finset.univ) => resources_nonneg M s)
    (Finset.mem_univ s)
  unfold resourceCap
  linarith

def rawFlow (h : H) (s : S) (c : ℝ) : ℝ :=
  Real.rpow c (-M.gamma h) * (c - M.floor h s)

def rawCap (h : H) : ℝ :=
  1 + ∑ s, resourceCap M * Real.rpow (M.floor h s) (-M.gamma h)

theorem rawCap_pos (h : H) : 0 < rawCap M h := by
  have hs : 0 ≤ ∑ s, resourceCap M * Real.rpow (M.floor h s) (-M.gamma h) :=
    Finset.sum_nonneg (fun s _ => mul_nonneg (resourceCap_pos M).le
      (Real.rpow_pos_of_pos (M.floor_pos h s) _).le)
  unfold rawCap
  linarith

theorem rawFlow_le_rawCap (h : H) (s : S) {c : ℝ}
    (hc : 0 < c) (hcap : c ≤ resourceCap M) : rawFlow M h s c ≤ rawCap M h := by
  unfold rawFlow
  by_cases he : c ≤ M.floor h s
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (Real.rpow_pos_of_pos hc _).le (sub_nonpos.mpr he)).trans (rawCap_pos M h).le
  · have hec : M.floor h s ≤ c := (lt_of_not_ge he).le
    have hp : Real.rpow c (-M.gamma h) ≤ Real.rpow (M.floor h s) (-M.gamma h) :=
      Real.rpow_le_rpow_of_nonpos (M.floor_pos h s) hec (by linarith [M.gamma_pos h])
    have hf : c - M.floor h s ≤ resourceCap M := by linarith [M.floor_pos h s]
    calc
      Real.rpow c (-M.gamma h) * (c - M.floor h s) ≤
          Real.rpow (M.floor h s) (-M.gamma h) * resourceCap M :=
        mul_le_mul hp hf (by linarith) (Real.rpow_pos_of_pos (M.floor_pos h s) _).le
      _ ≤ rawCap M h := by
        have hs : resourceCap M * Real.rpow (M.floor h s) (-M.gamma h) ≤
            ∑ t, resourceCap M * Real.rpow (M.floor h t) (-M.gamma h) := Finset.single_le_sum
          (fun s (_ : s ∈ Finset.univ) => mul_nonneg (resourceCap_pos M).le
            (Real.rpow_pos_of_pos (M.floor_pos h s) (-M.gamma h)).le)
          (Finset.mem_univ s)
        unfold rawCap
        rw [mul_comm]
        linarith


def flow (h : H) (s : S) (c : ℝ) := M.taste h s * rawFlow M h s c

def surplusCap (h : H) := (1 + ∑ s, M.taste h s) * rawCap M h

theorem surplusCap_pos (h : H) : 0 < surplusCap M h := by
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun s _ => (M.taste_pos h s).le)
  exact mul_pos (by linarith) (rawCap_pos M h)

theorem flow_le_surplusCap (h : H) (s : S) {c : ℝ}
    (hc : 0 < c) (hcap : c ≤ resourceCap M) : flow M h s c ≤ surplusCap M h := by
  have hs := Finset.single_le_sum (fun t (_ : t ∈ Finset.univ) => (M.taste_pos h t).le)
    (Finset.mem_univ s)
  exact (mul_le_mul_of_nonneg_left (rawFlow_le_rawCap M h s hc hcap)
    (M.taste_pos h s).le).trans (mul_le_mul_of_nonneg_right (by linarith) (rawCap_pos M h).le)

def stateCap (h : H) (s : S) := surplusCap M h / (1 - M.beta) / M.taste h s

theorem stateCap_pos (h : H) (s : S) : 0 < stateCap M h s :=
  div_pos (div_pos (surplusCap_pos M h) (sub_pos.mpr M.beta_lt_one)) (M.taste_pos h s)

variable {M T} {μ : H → ℝ} {z : AllocationPrices H J}

theorem inner_nodeQ_pos (hz : InnerConfiguration M T μ z) (h : H) (n : J) :
    0 < nodeQ M T z n h := by
  unfold nodeQ
  exact div_pos (mul_pos (utilityWeight_pos M T h n)
    (Real.rpow_pos_of_pos (hz.consumption_pos h n) _)) (hz.price_pos n)

theorem inner_nodeQ_antitone (hz : InnerConfiguration M T μ z)
    (h : H) (n : J) (hn : n ≠ T.root) :
    nodeQ M T z n h ≤ nodeQ M T z (T.parent n) h := by
  simpa only [incomingQ, if_neg hn] using hz.multiplier_drop h n

theorem inner_surplus_summable (hz : InnerConfiguration M T μ z) (h : H) :
    Summable (fun n => z.price n * (z.consumption h n - M.floor h (T.shock n))) := by
  have he : (fun n => wealthIntegrand M T z h T.root n) =
      (fun n => z.price n * (z.consumption h n - M.floor h (T.shock n))) := by
    funext n
    simp only [wealthIntegrand, if_pos (root_ancestor M T n)]
  rw [← he]
  exact (hz.wealthIntegrand_norm_summable h T.root).of_norm

theorem inner_weighted_wealth (hz : InnerConfiguration M T μ z) (h : H) (origin : J) :
    Summable (fun n => if T.toRootedTree.Ancestor origin n then
      discountProbability M T n * flow M h (T.shock n) (z.consumption h n) else 0) ∧
    nodeQ M T z origin h * infiniteWealth M T h z.price (z.consumption h) origin =
      ∑' n, if T.toRootedTree.Ancestor origin n then
        discountProbability M T n * flow M h (T.shock n) (z.consumption h n) else 0 := by
  have hf := InfiniteAdjoint.local_weighted_wealth T.toRootedTree
    (fun n => nodeQ M T z n h)
    (fun n => z.price n * (z.consumption h n - M.floor h (T.shock n)))
    (inner_nodeQ_pos hz h) (inner_nodeQ_antitone hz h) (inner_surplus_summable hz h)
    (fun n hn => by simpa only [incomingQ, if_neg hn, infiniteWealth]
      using hz.complementarity h n) origin
  have he : ∀ n, nodeQ M T z n h *
      (z.price n * (z.consumption h n - M.floor h (T.shock n))) =
      discountProbability M T n * flow M h (T.shock n) (z.consumption h n) := by
    intro n
    unfold nodeQ flow rawFlow utilityWeight
    field_simp [(hz.price_pos n).ne']
    <;> ring
  simp_rw [he] at hf
  exact hf

theorem inner_weighted_wealth_bound (hz : InnerConfiguration M T μ z)
    (h : H) (origin : J) :
    nodeQ M T z origin h * infiniteWealth M T h z.price (z.consumption h) origin ≤
      discountProbability M T origin * (surplusCap M h / (1 - M.beta)) := by
  rw [(inner_weighted_wealth hz h origin).2]
  have hpoint : ∀ n, (if T.toRootedTree.Ancestor origin n then
      discountProbability M T n * flow M h (T.shock n) (z.consumption h n) else 0) ≤
      conditionalDiscount M T origin n * surplusCap M h := by
    intro n
    unfold conditionalDiscount
    split_ifs
    · exact mul_le_mul_of_nonneg_left
        (flow_le_surplusCap M h (T.shock n) (hz.consumption_pos h n)
          ((hz.consumption_le_resources h n).trans (resources_le_cap M _)))
        (discountProbability_pos M T n).le
    · simp
  calc
    _ ≤ ∑' n, conditionalDiscount M T origin n * surplusCap M h :=
      Summable.tsum_le_tsum hpoint (inner_weighted_wealth hz h origin).1
        ((conditionalDiscount_summable M T origin).mul_right _)
    _ = (∑' n, conditionalDiscount M T origin n) * surplusCap M h := tsum_mul_right
    _ ≤ (discountProbability M T origin / (1 - M.beta)) * surplusCap M h :=
      mul_le_mul_of_nonneg_right (conditionalDiscount_tsum_le M T origin)
        (surplusCap_pos M h).le
    _ = _ := by ring

theorem inner_flow_lower_bound (hz : InnerConfiguration M T μ z)
    (h : H) (origin : J) :
    -(surplusCap M h / (1 - M.beta)) ≤
      flow M h (T.shock origin) (z.consumption h origin) := by
  let f : J → ℝ := fun n => if T.toRootedTree.Ancestor origin n then
    discountProbability M T n * flow M h (T.shock n) (z.consumption h n) else 0
  have hf : Summable f := (inner_weighted_wealth hz h origin).1
  have hr : Summable (fun n => if n = origin then 0 else f n) := by
    apply Summable.of_norm_bounded (fun n => ‖f n‖) hf.norm
    intro n
    split_ifs <;> simp
  have hpoint : ∀ n, (if n = origin then 0 else f n) ≤
      conditionalDiscount M T origin n * surplusCap M h := by
    intro n
    by_cases hn : n = origin
    · simp only [if_pos hn]
      unfold conditionalDiscount
      split_ifs
      · exact mul_nonneg (discountProbability_pos M T n).le (surplusCap_pos M h).le
      · simp
    · simp only [if_neg hn]
      dsimp [f]
      unfold conditionalDiscount
      split_ifs
      · exact mul_le_mul_of_nonneg_left
          (flow_le_surplusCap M h (T.shock n) (hz.consumption_pos h n)
            ((hz.consumption_le_resources h n).trans (resources_le_cap M _)))
          (discountProbability_pos M T n).le
      · simp
  have hrbound : (∑' n, if n = origin then 0 else f n) ≤
      discountProbability M T origin * (surplusCap M h / (1 - M.beta)) := by
    calc
      _ ≤ ∑' n, conditionalDiscount M T origin n * surplusCap M h :=
        Summable.tsum_le_tsum hpoint hr ((conditionalDiscount_summable M T origin).mul_right _)
      _ = (∑' n, conditionalDiscount M T origin n) * surplusCap M h := tsum_mul_right
      _ ≤ (discountProbability M T origin / (1 - M.beta)) * surplusCap M h :=
        mul_le_mul_of_nonneg_right (conditionalDiscount_tsum_le M T origin)
          (surplusCap_pos M h).le
      _ = _ := by ring
  have htotal : 0 ≤ ∑' n, f n := by
    rw [← (inner_weighted_wealth hz h origin).2]
    exact mul_nonneg (inner_nodeQ_pos hz h origin).le (hz.wealth_nonneg h origin)
  rw [hf.tsum_eq_add_tsum_ite origin] at htotal
  have hfo : f origin = discountProbability M T origin *
      flow M h (T.shock origin) (z.consumption h origin) := by
    simp only [f, if_pos (Compatibility.ancestor_self T.toRootedTree origin)]
  rw [hfo] at htotal
  apply (mul_le_mul_left (discountProbability_pos M T origin)).mp
  nlinarith

/-- A numerical CRRA lower bound; it uses only a positive floor and a lower
bound on the signed marginal-utility flow. -/
theorem consumption_lower_of_flow {γ e K c : ℝ} (hγ : 0 < γ)
    (he : 0 < e) (hK : 0 < K) (hc : 0 < c)
    (hf : -K ≤ c ^ (-γ) * (c - e)) :
    min (e / 2) ((e / (2 * (K + 1))) ^ (1 / γ)) ≤ c := by
  by_contra hle
  have hlt := lt_of_not_ge hle
  have hc1 : c < e / 2 := hlt.trans_le (min_le_left _ _)
  have hc2 : c < (e / (2 * (K + 1))) ^ (1 / γ) :=
    hlt.trans_le (min_le_right _ _)
  have hb : 0 < e / (2 * (K + 1)) := by positivity
  have hpow : c ^ γ < e / (2 * (K + 1)) := by
    calc
      c ^ γ < ((e / (2 * (K + 1))) ^ (1 / γ)) ^ γ :=
        Real.rpow_lt_rpow hc.le hc2 hγ
      _ = e / (2 * (K + 1)) := by
        rw [← Real.rpow_mul hb.le, one_div_mul_cancel hγ.ne', Real.rpow_one]
  have hid : c ^ γ * c ^ (-γ) = 1 := by
    rw [← Real.rpow_add hc]
    simp
  have hmult := mul_le_mul_of_nonneg_left hf (Real.rpow_pos_of_pos hc γ).le
  have hsmall := (lt_div_iff₀ (show 0 < 2 * (K + 1) by positivity)).mp hpow
  have hright : c ^ γ * (c ^ (-γ) * (c - e)) = c - e := by
    rw [← mul_assoc, hid, one_mul]
  rw [hright] at hmult
  have hp := Real.rpow_pos_of_pos hc γ
  nlinarith

variable (M)

def consumptionFloor (h : H) (s : S) : ℝ :=
  min (M.floor h s / 2)
    (Real.rpow (M.floor h s / (2 * (stateCap M h s + 1)))
      (1 / M.gamma h))

theorem consumptionFloor_pos (h : H) (s : S) : 0 < consumptionFloor M h s := by
  unfold consumptionFloor
  apply lt_min
  · exact div_pos (M.floor_pos h s) (by norm_num)
  · apply Real.rpow_pos_of_pos
    have hp := stateCap_pos M h s
    exact div_pos (M.floor_pos h s) (mul_pos (by norm_num) (by linarith))

variable {M}

theorem inner_consumption_lower (hz : InnerConfiguration M T μ z) (h : H) (n : J) :
    consumptionFloor M h (T.shock n) ≤ z.consumption h n := by
  apply consumption_lower_of_flow (M.gamma_pos h) (M.floor_pos h (T.shock n))
    (stateCap_pos M h (T.shock n)) (hz.consumption_pos h n)
  unfold stateCap
  rw [← neg_div]
  apply (div_le_iff₀ (M.taste_pos h _)).mpr
  rw [mul_comm]
  exact inner_flow_lower_bound hz h n

variable (M)

/-- A positive, shock-independent primitive lower bound. -/
def uniformConsumptionFloor (h : H) : ℝ :=
  1 / (1 + ∑ s, (consumptionFloor M h s)⁻¹)

theorem uniformConsumptionFloor_pos (h : H) : 0 < uniformConsumptionFloor M h := by
  have hs : 0 ≤ ∑ s, (consumptionFloor M h s)⁻¹ :=
    Finset.sum_nonneg (fun s _ => (inv_pos.mpr (consumptionFloor_pos M h s)).le)
  unfold uniformConsumptionFloor
  positivity

theorem uniformConsumptionFloor_le (h : H) (s : S) :
    uniformConsumptionFloor M h ≤ consumptionFloor M h s := by
  have hs : 0 ≤ ∑ s, (consumptionFloor M h s)⁻¹ :=
    Finset.sum_nonneg (fun s _ => (inv_pos.mpr (consumptionFloor_pos M h s)).le)
  have ht : (consumptionFloor M h s)⁻¹ ≤ ∑ t, (consumptionFloor M h t)⁻¹ :=
    Finset.single_le_sum
      (fun t (_ : t ∈ Finset.univ) => (inv_pos.mpr (consumptionFloor_pos M h t)).le)
      (Finset.mem_univ s)
  unfold uniformConsumptionFloor
  apply (div_le_iff₀ (show 0 < 1 + ∑ s, (consumptionFloor M h s)⁻¹ by linarith)).mpr
  have hm := mul_le_mul_of_nonneg_left ht (consumptionFloor_pos M h s).le
  rw [mul_inv_cancel₀ (consumptionFloor_pos M h s).ne'] at hm
  nlinarith [consumptionFloor_pos M h s]

def wealthCap (h : H) : ℝ :=
  Real.rpow (resourceCap M) (M.gamma h) * (1 + ∑ s, stateCap M h s)

theorem wealthCap_pos (h : H) : 0 < wealthCap M h := by
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun s _ => (stateCap_pos M h s).le)
  exact mul_pos (Real.rpow_pos_of_pos (resourceCap_pos M) _) (by linarith)

variable {M}

theorem inner_consumption_uniform_lower (hz : InnerConfiguration M T μ z) (h : H) (n : J) :
    uniformConsumptionFloor M h ≤ z.consumption h n :=
  (uniformConsumptionFloor_le M h (T.shock n)).trans (inner_consumption_lower hz h n)

theorem inner_wealth_price_bound (hz : InnerConfiguration M T μ z) (h : H) (n : J) :
    infiniteWealth M T h z.price (z.consumption h) n ≤ z.price n * wealthCap M h := by
  have hid : (z.consumption h n) ^ (M.gamma h) *
      (z.consumption h n) ^ (-M.gamma h) = 1 := by
    rw [← Real.rpow_add (hz.consumption_pos h n)]
    simp
  have hqa : z.price n * (z.consumption h n) ^ (M.gamma h) * nodeQ M T z n h =
      utilityWeight M T h n := by
    calc
      _ = utilityWeight M T h n * ((z.consumption h n) ^ (M.gamma h) *
          (z.consumption h n) ^ (-M.gamma h)) := by
        unfold nodeQ
        field_simp [(hz.price_pos n).ne']
        <;> ring
      _ = _ := by rw [hid, mul_one]
  have hw : infiniteWealth M T h z.price (z.consumption h) n ≤
      z.price n * ((z.consumption h n) ^ (M.gamma h) *
        stateCap M h (T.shock n)) := by
    apply (mul_le_mul_left (utilityWeight_pos M T h n)).mp
    calc
      _ = (z.price n * (z.consumption h n) ^ (M.gamma h)) *
          (nodeQ M T z n h * infiniteWealth M T h z.price (z.consumption h) n) := by
        rw [← mul_assoc, hqa]
      _ ≤ (z.price n * (z.consumption h n) ^ (M.gamma h)) *
          (discountProbability M T n * (surplusCap M h / (1 - M.beta))) :=
        mul_le_mul_of_nonneg_left (inner_weighted_wealth_bound hz h n)
          (mul_pos (hz.price_pos n) (Real.rpow_pos_of_pos (hz.consumption_pos h n) _)).le
      _ = _ := by
        unfold utilityWeight stateCap
        field_simp [(M.taste_pos h (T.shock n)).ne', (sub_pos.mpr M.beta_lt_one).ne']
        <;> ring
  apply hw.trans
  apply mul_le_mul_of_nonneg_left _ (hz.price_pos n).le
  unfold wealthCap
  have hs := Finset.single_le_sum (fun s (_ : s ∈ Finset.univ) => (stateCap_pos M h s).le)
    (Finset.mem_univ (T.shock n))
  exact mul_le_mul (Real.rpow_le_rpow (hz.consumption_pos h n).le
    ((hz.consumption_le_resources h n).trans (resources_le_cap M _)) (M.gamma_pos h).le)
    (by linarith) (stateCap_pos M h _).le (Real.rpow_pos_of_pos (resourceCap_pos M) _).le

end MarkovEquilibrium.PrimitiveBounds
