import MarkovEquilibrium.DemandCut

/-! # Primitive estimates that are uniform across finite cutoffs

The product of a household's effective marginal value and subtree wealth
has an exact local accounting identity. A backward induction bounds it
using only the discounted probabilities and the flow caps.
-/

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

abbrev valAt (M : Economy H S) (T : EventTree M J) (z : AllocationPrices H J)
    (h : H) (n : J) : ℝ :=
  nodeQ M T z n h * infiniteWealth M T h z.price (z.consumption h) n

omit [Countable J] in
theorem value_eq (hz : Cut M T K μ z) (h : H) (n : J) (hn : T.depth n ≤ K) :
    valAt M T z h n =
      discountProbability M T n * flow M h (T.shock n) (z.consumption h n) +
      ∑ m ∈ T.children n, valAt M T z h m := by
  have hw : infiniteWealth M T h z.price (z.consumption h) n =
      z.price n * (z.consumption h n - M.floor h (T.shock n)) +
        ∑ m ∈ T.children n, infiniteWealth M T h z.price (z.consumption h) m :=
    subtreeFlow_split M T
      (hz.finite_support (fun i => z.consumption h i - M.floor h (T.shock i))) n
  unfold valAt
  rw [hw, mul_add, Finset.mul_sum]
  congr 1
  · unfold nodeQ utilityWeight flow rawFlow
    field_simp [(hz.price_pos n hn).ne']
    ring
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨hm0, hm1⟩ := (T.child_iff n m).mp hm
  have hcomp := hz.complementarity h m
  rw [incomingQ, if_neg hm0, hm1, sub_mul] at hcomp
  exact sub_eq_zero.mp hcomp

omit [Countable J] in
private theorem next_bound (h : H) (n : J)
    (hb : ∀ m ∈ T.children n, valAt M T z h m ≤
      discountProbability M T m * (surplusCap M h / (1 - M.beta))) :
    (∑ m ∈ T.children n, valAt M T z h m) ≤
      discountProbability M T n * M.beta * (surplusCap M h / (1 - M.beta)) := by
  have hs := generation_discount_sum M T n 1
  have hg : generation M T n 1 = T.children n := by
    rw [generation_succ, generation_zero, Finset.singleton_biUnion]
  rw [hg, pow_one] at hs
  rw [← hs, Finset.sum_mul]
  exact Finset.sum_le_sum hb

theorem weighted_bound (hz : Cut M T K μ z) (h : H) (n : J) :
    valAt M T z h n ≤ discountProbability M T n * (surplusCap M h / (1 - M.beta)) := by
  have hB : 0 < 1 - M.beta := sub_pos.mpr M.beta_lt_one
  suffices ∀ k : ℕ, ∀ v, K < T.depth v + k →
      valAt M T z h v ≤ discountProbability M T v * (surplusCap M h / (1 - M.beta)) from
    this (K+1) n (by omega)
  intro k
  induction k with
  | zero =>
    intro v hv
    rw [valAt, after_zero (M := M) (T := T) (z := z) hz.price_zero h v (by omega), mul_zero]
    exact (mul_pos (discountProbability_pos M T v) (div_pos (surplusCap_pos M h) hB)).le
  | succ k ih =>
    intro v hv
    by_cases hs : T.depth v ≤ K
    · rw [hz.value_eq h v hs]
      have hm : ∀ m ∈ T.children v, valAt M T z h m ≤
          discountProbability M T m * (surplusCap M h / (1 - M.beta)) := by
        intro m hm
        have hm' := (T.child_iff v m).mp hm
        have hd := T.depth_parent m hm'.1
        rw [hm'.2] at hd
        exact ih m (by omega)
      have hstep := add_le_add (mul_le_mul_of_nonneg_left
        (flow_le_surplusCap M h (T.shock v) (hz.consumption_pos h v)
          ((hz.consumption_le_resources h v).trans (resources_le_cap M _)))
        (discountProbability_pos M T v).le) (next_bound h v hm)
      apply hstep.trans
      apply le_of_eq
      field_simp
      ring
    · rw [valAt, after_zero (M := M) (T := T) (z := z) hz.price_zero h v (by omega), mul_zero]
      exact (mul_pos (discountProbability_pos M T v) (div_pos (surplusCap_pos M h) hB)).le

theorem flow_lower (hz : Cut M T K μ z) (h : H) (n : J) (hn : T.depth n ≤ K) :
    -(surplusCap M h / (1 - M.beta)) ≤ flow M h (T.shock n) (z.consumption h n) := by
  have hd := discountProbability_pos M T n
  have hv : 0 ≤ valAt M T z h n := mul_nonneg
    (div_nonneg (mul_nonneg (utilityWeight_pos M T h n).le
      (Real.rpow_pos_of_pos (hz.consumption_pos h n) _).le) (hz.price_nonneg n))
    (hz.wealth_nonneg h n)
  rw [hz.value_eq h n hn] at hv
  have hnb := next_bound h n (fun m _ => hz.weighted_bound h m)
  have hB : 0 < surplusCap M h / (1 - M.beta) :=
    div_pos (surplusCap_pos M h) (sub_pos.mpr M.beta_lt_one)
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hd.le M.beta_lt_one.le) hB.le
  apply (mul_le_mul_left hd).mp
  linarith

theorem consumption_floor (hz : Cut M T K μ z) (h : H) (n : J) (hn : T.depth n ≤ K) :
    uniformConsumptionFloor M h ≤ z.consumption h n := by
  apply (uniformConsumptionFloor_le M h (T.shock n)).trans
  apply consumption_lower_of_flow (M.gamma_pos h) (M.floor_pos h (T.shock n))
    (stateCap_pos M h (T.shock n)) (hz.consumption_pos h n)
  unfold stateCap
  rw [← neg_div]
  apply (div_le_iff₀ (M.taste_pos h _)).mpr
  rw [mul_comm]
  exact hz.flow_lower h n hn

theorem wealth_bound (hz : Cut M T K μ z) (h : H) (n : J) :
    infiniteWealth M T h z.price (z.consumption h) n ≤ z.price n * wealthCap M h := by
  by_cases hout : K < T.depth n
  · rw [after_zero (M := M) (T := T) (z := z) hz.price_zero h n hout, hz.price_zero n hout, zero_mul]
  have hn := le_of_not_gt hout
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
        field_simp [(hz.price_pos n hn).ne']
        ring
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
        mul_le_mul_of_nonneg_left (hz.weighted_bound h n)
          (mul_pos (hz.price_pos n hn) (Real.rpow_pos_of_pos (hz.consumption_pos h n) _)).le
      _ = _ := by
        unfold utilityWeight stateCap
        field_simp [(M.taste_pos h (T.shock n)).ne', (sub_pos.mpr M.beta_lt_one).ne']
        ring
  apply hw.trans
  apply mul_le_mul_of_nonneg_left _ (hz.price_pos n hn).le
  unfold wealthCap
  have hs := Finset.single_le_sum (fun s (_ : s ∈ Finset.univ) => (stateCap_pos M h s).le)
    (Finset.mem_univ (T.shock n))
  exact mul_le_mul (Real.rpow_le_rpow (hz.consumption_pos h n).le
    ((hz.consumption_le_resources h n).trans (resources_le_cap M _)) (M.gamma_pos h).le)
    (by linarith) (stateCap_pos M h _).le (Real.rpow_pos_of_pos (resourceCap_pos M) _).le


end Cut
end MarkovEquilibrium.FiniteLimit
