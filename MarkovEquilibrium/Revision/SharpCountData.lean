import MarkovEquilibrium.Revision.Every
import MarkovEquilibrium.Revision.Impatience

/-! Appendix C.3, Step 5. There are n+1 shocks indexed from zero.
The two endowments and the common transition row are the ones in the paper. -/

noncomputable section
namespace MarkovEquilibrium.Revision.SharpCount
open Classical Model Compatibility Continuation PrimitiveBounds Regularity
  TreeProbability Restriction TreeIsomorphism Impatient

def d (n : ℕ) : ℝ := 1 / (4 * ((n : ℝ) + 2))

lemma d_pos (n : ℕ) : 0 < d n := by unfold d; positivity

lemma d_small (n : ℕ) : d n < 1 := by
  rw [d, div_lt_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma d_eq (n : ℕ) : 4 * ((n : ℝ) + 2) * d n = 1 :=
  mul_div_cancel₀ _ (by positivity)

def first {n : ℕ} (s : Fin (n + 1)) : ℝ := 4 * ((s.val : ℝ) + 1) * d n

lemma first_pos {n : ℕ} (s : Fin (n + 1)) : 0 < first s :=
  mul_pos (by positivity) (d_pos n)

lemma second_pos {n : ℕ} (s : Fin (n + 1)) : 0 < 1 - d n - first s := by
  have h : (s.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ s.isLt
  unfold first
  linarith only [mul_le_mul_of_nonneg_right h (d_pos n).le, d_eq n, d_pos n]

def economy (n : ℕ) : Economy Bool (Fin (n + 1)) where
  beta := d n
  beta_pos := d_pos n
  beta_lt_one := d_small n
  gamma := fun _ => 1
  gamma_pos := fun _ => one_pos
  taste := fun _ _ => 1
  taste_pos := fun _ _ => one_pos
  floor i s := if i then 1 - d n - first s else first s
  floor_pos := by
    intro i s
    cases i
    · exact first_pos s
    exact second_pos s
  pledgeable := fun _ _ => d n / 2
  pledgeable_nonneg := fun _ _ => (half_pos (d_pos n)).le
  pledgeable_sum_pos := by
    intro s
    rw [Fintype.sum_bool, add_halves]
    exact d_pos n
  transition := fun _ _ => 1 / ((n : ℝ) + 1)
  transition_nonneg := by intros; positivity
  transition_sum := by
    intro s
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    exact mul_div_cancel₀ _ (by positivity)

variable {n : ℕ} {J : Type*} [Countable J] {T : EventTree (economy n) J}
  {z : AllocationPrices Bool J}

lemma resources (s : Fin (n + 1)) : (economy n).resources s = 1 := by
  simp only [Economy.resources, Fintype.sum_bool, Economy.endowment, economy, if_true, if_false,
    Bool.false_eq_true]
  ring

lemma log_flow (s : Fin (n + 1)) (i : Bool) (c : ℝ) :
    flow (economy n) i s c = (c - (economy n).floor i s) / c := by
  unfold flow rawFlow
  change 1 * (c ^ (-(1 : ℝ)) * (c - (economy n).floor i s)) = _
  rw [Real.rpow_neg_one, one_mul, div_eq_inv_mul]

variable (hz : CompetitiveEquilibrium (economy n) T z)
include hz

lemma clear (v : J) : z.consumption true v + z.consumption false v = 1 := by
  simpa only [Fintype.sum_bool, resources] using hz.2.2.1 v

lemma weight (v : J) (i : Bool) : nodeWeights (economy n) T z v i = z.consumption i v := by
  let k := z.price v / discountProbability (economy n) T v
  have hq (h : Bool) : (nodeQ (economy n) T z v h)⁻¹ = k * z.consumption h v := by
    have he : nodeQ (economy n) T z v h =
        discountProbability (economy n) T v * 1 * (z.consumption h v) ^ (-(1:ℝ)) / z.price v := rfl
    rw [he, Real.rpow_neg_one, inv_div, mul_one, div_mul_eq_div_div, div_inv_eq_mul]
  have hk : 0 < k := div_pos (hz.1 v) (discountProbability_pos _ _ _)
  simp only [nodeWeights, normalizedInverse, hq, ← Finset.mul_sum, hz.2.2.1, resources, mul_one]
  field_simp [hk.ne']

lemma Z_le (i : Bool) (v : J) :
    Z (economy n) T z i v ≤ 1 / (1 - d n) := by
  have ha := ce_innerConfiguration _ _ hz
  have h1 (m : J) : flow (economy n) i (T.shock m) (z.consumption i m) ≤ 1 := by
    rw [log_flow, div_le_iff₀ (ha.consumption_pos i m), one_mul]
    exact sub_le_self _ ((economy n).floor_pos i _).le
  rw [Z, div_le_iff₀ (discountProbability_pos _ _ _), (inner_weighted_wealth ha i v).2]
  have hle : (∑' m, if T.toRootedTree.Ancestor v m then
      discountProbability (economy n) T m * flow (economy n) i (T.shock m) (z.consumption i m)
      else 0) ≤ ∑' m, conditionalDiscount (economy n) T v m := by
    refine Summable.tsum_le_tsum ?_ (inner_weighted_wealth ha i v).1 (conditionalDiscount_summable _ _ _)
    intro m
    unfold conditionalDiscount
    split_ifs
    · exact mul_le_of_le_one_right (discountProbability_pos _ _ _).le (h1 m)
    exact le_rfl
  apply (hle.trans (conditionalDiscount_tsum_le _ _ _)).trans_eq
  change _ / (1 - d n) = _
  ring

lemma future_le (i : Bool) (v : J) :
    future (economy n) T z i v ≤ d n / (1 - d n) := by
  have e : ∑ m ∈ T.children v, discountProbability (economy n) T m =
      discountProbability (economy n) T v * d n := by
    have e' : generation (economy n) T v 1 = T.children v := by
      rw [generation_succ, generation_zero, Finset.singleton_biUnion]
    simpa only [e', pow_one] using generation_discount_sum (economy n) T v 1
  rw [future, div_le_iff₀ (discountProbability_pos _ _ _)]
  calc
    _ ≤ ∑ m ∈ T.children v, discountProbability (economy n) T m * (1 / (1 - d n)) :=
      Finset.sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left (Z_le hz i m)
        (discountProbability_pos _ _ _).le)
    _ = _ := by rw [← Finset.sum_mul, e]; ring

/-- At log utility, g ≤ 1 and hence c ≥ (1 - β)e. -/
lemma lower (i : Bool) (v : J) :
    (1 - d n) * (economy n).floor i (T.shock v) ≤ z.consumption i v := by
  have ha := ce_innerConfiguration _ _ hz
  have hh := Z_nonneg ha i v
  rw [Z_split ha, log_flow] at hh
  have h : -d n / (1 - d n) ≤ (z.consumption i v - (economy n).floor i (T.shock v)) /
      z.consumption i v := by
    rw [neg_div]
    linarith only [hh, future_le hz i v]
  rw [div_le_div_iff₀ (sub_pos.mpr (d_small n)) (ha.consumption_pos i v)] at h
  linarith only [h]

lemma location (v : J) : first (T.shock v) - d n < z.consumption false v ∧
    z.consumption false v < first (T.shock v) + d n + d n := by
  have h1 : (1 - d n) * first (T.shock v) ≤ z.consumption false v := lower hz false v
  have h2 : (1 - d n) * (1 - d n - first (T.shock v)) ≤ z.consumption true v := lower hz true v
  have h3 := mul_pos (d_pos n) (second_pos (T.shock v))
  have h4 := mul_pos (d_pos n) (first_pos (T.shock v))
  constructor <;> linarith only [h1, h2, h3, h4, clear hz v, sq_nonneg (d n)]

lemma shock_lt {u v : J} (h : T.shock u < T.shock v) :
    z.consumption false u < z.consumption false v := by
  have he : ((T.shock u).val : ℝ) + 1 ≤ (T.shock v).val := by
    exact_mod_cast (show (T.shock u).val + 1 ≤ (T.shock v).val from h)
  have a := (location hz u).2
  have b := (location hz v).1
  unfold first at a b
  linarith only [a, b, mul_le_mul_of_nonneg_right he (d_pos n).le, d_pos n]

lemma shock_eq {u v : J} (h : nodeWeights (economy n) T z u = nodeWeights (economy n) T z v) :
    T.shock u = T.shock v := by
  have he := congrFun h false
  rw [weight hz, weight hz] at he
  exact le_antisymm (le_of_not_gt (fun h => (shock_lt hz h).ne he.symm))
    (le_of_not_gt (fun h => (shock_lt hz h).ne he))

/-- A household whose normalized weight rises cannot consume more than
its nonpledgeable endowment at that history. -/
lemma cap (v : J) (i : Bool) (hr : nodeWeights (economy n) T z (T.parent v) i <
    nodeWeights (economy n) T z v i) : z.consumption i v ≤ (economy n).floor i (T.shock v) := by
  have ha := ce_innerConfiguration _ _ hz
  have h := ContinuationAccounting.wealth_split _ _ ha i v
  rw [zero_on_rise _ _ hz i v hr] at h
  have hnn := Finset.sum_nonneg (s := T.children v) (fun j _ => ha.wealth_nonneg i j)
  apply sub_nonpos.mp
  apply (mul_le_mul_left (hz.1 v)).mp
  rw [mul_zero]
  linarith

end MarkovEquilibrium.Revision.SharpCount
