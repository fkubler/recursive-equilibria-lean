import MarkovEquilibrium.Compatibility
import MarkovEquilibrium.TreeProbability

/-!
# Primitive regularity of competitive equilibria

Autarky admissibility, finiteness of expected utility, and interiority are
proved from the household optimization problem. The discount-mass
summability parameter is supplied by the event-tree probability theorem.
-/

noncomputable section
open scoped BigOperators Topology
open Filter Set

namespace MarkovEquilibrium.Regularity
open Model Compatibility

section Utility

theorem realUtility_strictMonoOn (g : ℝ) : StrictMonoOn (realUtility g) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
  · intro x hx
    exact (hasDerivAt_realUtility (g := g) hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := interior_subset hx
    rw [(hasDerivAt_realUtility (g := g) hx').deriv]
    exact Real.rpow_pos_of_pos hx' _

theorem utility_eq_real_of_lt_one {g x : ℝ} (hg : g < 1) (hx : 0 ≤ x) :
    utility g x = (realUtility g x : EReal) := by
  rcases eq_or_lt_of_le hx with he | hp
  · rw [← he]
    simp [utility, hg, realUtility, ne_of_lt hg, Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hg))]
  · exact utility_eq_real hp

theorem realUtility_nonneg_of_lt_one {g x : ℝ} (hg : g < 1) (hx : 0 ≤ x) :
    0 ≤ realUtility g x := by
  simp only [realUtility, if_neg (ne_of_lt hg)]
  exact div_nonneg (Real.rpow_nonneg hx _) (sub_pos.mpr hg).le

theorem realUtility_zero_of_lt_one {g : ℝ} (hg : g < 1) : realUtility g 0 = 0 := by
  simp [realUtility, ne_of_lt hg, Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hg))]

theorem realUtility_pos_of_lt_one {g x : ℝ} (hg : g < 1) (hx : 0 < x) :
    0 < realUtility g x := by
  simp only [realUtility, if_neg (ne_of_lt hg)]
  exact div_pos (Real.rpow_pos_of_pos hx _) (sub_pos.mpr hg)

theorem realUtility_le_of_nonneg {g c R : ℝ} (hg : g < 1)
    (hc : 0 ≤ c) (hR : 0 < R) (hcR : c ≤ R) : realUtility g c ≤ realUtility g R := by
  rcases eq_or_lt_of_le hc with he | hp
  · rw [← he, realUtility_zero_of_lt_one hg]
    exact realUtility_nonneg_of_lt_one hg hR.le
  · exact (realUtility_strictMonoOn g).monotoneOn hp hR hcR

theorem realUtility_mix_lower {g c e ε : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hc : 0 ≤ c) (he : 0 ≤ e) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - ε) * realUtility g c + ε * realUtility g e ≤
      realUtility g ((1 - ε) * c + ε * e) := by
  have hp := (Real.concaveOn_rpow (show 0 ≤ 1 - g by linarith) (show 1 - g ≤ 1 by linarith)).2
    hc he (sub_nonneg.mpr hε1) hε0 (show 1 - ε + ε = 1 by ring)
  simp only [smul_eq_mul] at hp
  have hd := div_le_div_of_nonneg_right hp (show 0 ≤ 1 - g by linarith)
  simpa only [realUtility, if_neg (ne_of_lt hg1), add_div, mul_div_assoc] using hd

theorem realUtility_mul_of_lt_one {g ε e : ℝ} (hg : g < 1) (hε : 0 ≤ ε) (he : 0 ≤ e) :
    realUtility g (ε * e) = Real.rpow ε (1 - g) * realUtility g e := by
  simp only [realUtility, if_neg (ne_of_lt hg)]
  change (ε * e) ^ (1 - g) / (1 - g) = ε ^ (1 - g) * (e ^ (1 - g) / (1 - g))
  rw [Real.mul_rpow hε he]
  ring

theorem tendsto_rpow_neg_nhdsGT_zero {g : ℝ} (hg : 0 < g) :
    Tendsto (fun ε : ℝ => Real.rpow ε (-g)) (𝓝[>] 0) atTop := by
  have ht := (tendsto_rpow_atTop hg).comp tendsto_inv_nhdsGT_zero
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  change (ε⁻¹) ^ g = ε ^ (-g)
  rw [Real.inv_rpow hε'.le, Real.rpow_neg hε'.le]

theorem weighted_utility_le_cap {g a c R : ℝ} (ha : 0 < a)
    (hc : 0 ≤ c) (hR : 0 < R) (hcR : c ≤ R) :
    (a : EReal) * utility g c ≤ ((a * max 0 (realUtility g R) : ℝ) : EReal) := by
  rcases eq_or_lt_of_le hc with he | hp
  · rw [← he]
    by_cases hg : g < 1
    · simp only [utility, le_refl, ↓reduceIte, hg, mul_zero]
      exact_mod_cast mul_nonneg ha.le (le_max_left 0 (realUtility g R))
    · simp only [utility, le_refl, ↓reduceIte, hg, EReal.coe_mul_bot_of_pos ha, bot_le]
  · rw [utility_eq_real hp, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    apply mul_le_mul_of_nonneg_left _ ha.le
    exact ((realUtility_strictMonoOn g).monotoneOn hp hR hcR).trans (le_max_right _ _)

theorem summable_real_of_summable_coe {J : Type*} {f : J → ℝ}
    (hf : Summable (fun n => (f n : EReal)))
    (ht : (∑' n, (f n : EReal)) ≠ ⊤) (hb : (∑' n, (f n : EReal)) ≠ ⊥) :
    Summable f := by
  have hsum := hf.hasSum
  rw [← EReal.coe_toReal ht hb] at hsum
  have hmap : ∀ s : Finset J, (∑ n ∈ s, (f n : EReal)) = ((∑ n ∈ s, f n : ℝ) : EReal) :=
    fun s => (map_sum realToEReal f s).symm
  simp only [HasSum, hmap, EReal.tendsto_coe] at hsum
  exact ⟨_, hsum⟩

theorem tsum_eq_bot_of_term_eq_bot {J : Type*} {f : J → EReal} {n : J} (hn : f n = ⊥) :
    (∑' j, f j) = ⊥ := by
  classical
  have hs : HasSum f ⊥ := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({n} : Finset J)] with s hsn
    have hnmem : n ∈ s := hsn (Finset.mem_singleton_self n)
    exact (WithBot.sum_eq_bot_iff.mpr ⟨n, hnmem, hn⟩).symm
  exact hs.tsum_eq

end Utility

section Economy
variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable (M : Economy H S) (T : EventTree M J)

theorem discount_pos (n : J) : 0 < discountProbability M T n :=
  mul_pos (pow_pos M.beta_pos _) (T.probability_pos n)

theorem resources_pos (h : H) (s : S) : 0 < M.resources s := by
  apply (endowment_pos M h s).trans_le
  exact Finset.single_le_sum (fun j _ => (endowment_pos M j s).le) (Finset.mem_univ h)

theorem summable_discount_shock
    (ha : Summable (discountProbability M T)) (f : S → ℝ) :
    Summable (fun n => discountProbability M T n * f (T.shock n)) := by
  apply Summable.of_norm_bounded
    (fun n => discountProbability M T n * ∑ s, |f s|) (ha.mul_right _)
  intro n
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (discount_pos M T n), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun s _ => abs_nonneg (f s)) (Finset.mem_univ (T.shock n)))
    (discount_pos M T n).le

theorem summable_utilityWeight_shock
    (ha : Summable (discountProbability M T)) (h : H) (f : S → ℝ) :
    Summable (fun n => utilityWeight M T h n * f (T.shock n)) := by
  simpa only [utilityWeight, mul_assoc] using
    summable_discount_shock M T ha (fun s => M.taste h s * f s)

theorem ce_autarky_feasible {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z)
    (ha : Summable (discountProbability M T)) (h : H) :
    HouseholdFeasible M T h z.price (fun n => M.endowment h (T.shock n)) := by
  have hepos : ∀ n, 0 < M.endowment h (T.shock n) := fun n => endowment_pos M h _
  have hes := summable_utilityWeight_shock M T ha h (fun s => realUtility (M.gamma h) (M.endowment h s))
  refine ⟨fun n => (hepos n).le, (hz.2.2.2 h).1.2.2.1,
    (hz.2.2.2 h).1.2.2.1, utility_summable_real M T h _ hepos hes, le_rfl, ?_⟩
  intro v hv
  unfold infiniteWealth
  apply tsum_nonneg
  intro n
  split_ifs
  · exact mul_nonneg (hz.1 n).le (by dsimp [Economy.endowment]; linarith [M.pledgeable_nonneg h (T.shock n)])
  · exact le_rfl

theorem ce_lifetimeUtility_ne_bot {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z)
    (ha : Summable (discountProbability M T)) (h : H) :
    lifetimeUtility M T h (z.consumption h) ≠ ⊥ := by
  have hmax := (hz.2.2.2 h).2 _ (ce_autarky_feasible M T hz ha h)
  have hes := summable_utilityWeight_shock M T ha h (fun s => realUtility (M.gamma h) (M.endowment h s))
  rw [lifetimeUtility_eq_real M T h _ (fun n => endowment_pos M h _) hes] at hmax
  exact ne_of_gt ((EReal.bot_lt_coe _).trans_le hmax)

theorem ce_lifetimeUtility_ne_top {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z)
    (ha : Summable (discountProbability M T)) (h : H) :
    lifetimeUtility M T h (z.consumption h) ≠ ⊤ := by
  let cap : S → ℝ := fun s => max 0 (realUtility (M.gamma h) (M.resources s))
  have hcap := summable_utilityWeight_shock M T ha h cap
  have hcap' := hcap.hasSum.map realToEReal realToEReal_continuous
  have hle : lifetimeUtility M T h (z.consumption h) ≤
      ((∑' n, utilityWeight M T h n * cap (T.shock n) : ℝ) : EReal) := by
    apply le_of_tendsto_of_tendsto' (hz.2.2.2 h).1.2.2.2.1.hasSum hcap'
    intro s
    apply Finset.sum_le_sum
    intro n hn
    exact weighted_utility_le_cap (utilityWeight_pos M T h n) ((hz.2.2.2 h).1.1 n)
      (resources_pos M h _) (ce_consumption_le_resources M T hz h n)
  exact ne_of_lt (hle.trans_lt (EReal.coe_lt_top _))

theorem ce_consumption_pos_of_one_le_gamma {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z)
    (ha : Summable (discountProbability M T)) (h : H) (hg : 1 ≤ M.gamma h) (n : J) :
    0 < z.consumption h n := by
  by_contra hn
  have hn0 : z.consumption h n = 0 := le_antisymm (not_lt.mp hn) ((hz.2.2.2 h).1.1 n)
  apply ce_lifetimeUtility_ne_bot M T hz ha h
  apply tsum_eq_bot_of_term_eq_bot (n := n)
  simp only [hn0, utility, le_refl, ↓reduceIte, not_lt.mpr hg,
    EReal.coe_mul_bot_of_pos (utilityWeight_pos M T h n)]

theorem ce_realUtility_summable_of_pos {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z)
    (ha : Summable (discountProbability M T)) (h : H)
    (hc : ∀ n, 0 < z.consumption h n) :
    Summable (fun n => utilityWeight M T h n * realUtility (M.gamma h) (z.consumption h n)) := by
  have hs := (hz.2.2.2 h).1.2.2.2.1
  have ht := ce_lifetimeUtility_ne_top M T hz ha h
  have hb := ce_lifetimeUtility_ne_bot M T hz ha h
  unfold lifetimeUtility at ht hb
  simp_rw [utility_eq_real (hc _), ← EReal.coe_mul] at hs ht hb
  exact summable_real_of_summable_coe hs ht hb

theorem realUtility_summable_bounded_of_lt_one
    (ha : Summable (discountProbability M T)) (h : H) (hg : M.gamma h < 1)
    (c : J → ℝ) (hc : ∀ n, 0 ≤ c n) (hcb : ∀ n, c n ≤ M.resources (T.shock n)) :
    Summable (fun n => utilityWeight M T h n * realUtility (M.gamma h) (c n)) := by
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (utilityWeight_pos M T h n).le (realUtility_nonneg_of_lt_one hg (hc n)))
    (fun n => ?_)
    (summable_utilityWeight_shock M T ha h (fun s => realUtility (M.gamma h) (M.resources s)))
  exact mul_le_mul_of_nonneg_left
    (realUtility_le_of_nonneg hg (hc n) (resources_pos M h _) (hcb n)) (utilityWeight_pos M T h n).le

theorem lifetimeUtility_eq_real_nonneg_of_lt_one (h : H) (hg : M.gamma h < 1)
    (c : J → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hs : Summable (fun n => utilityWeight M T h n * realUtility (M.gamma h) (c n))) :
    lifetimeUtility M T h c =
      ((∑' n, utilityWeight M T h n * realUtility (M.gamma h) (c n) : ℝ) : EReal) := by
  unfold lifetimeUtility
  simp_rw [utility_eq_real_of_lt_one hg (hc _), ← EReal.coe_mul]
  exact coe_tsum hs

def autarkyMix (h : H) (c : J → ℝ) (ε : ℝ) (n : J) : ℝ :=
  (1 - ε) * c n + ε * M.endowment h (T.shock n)

theorem ce_autarkyMix_pos {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ n, 0 < autarkyMix M T h (z.consumption h) ε n := by
  intro n
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hε1) ((hz.2.2.2 h).1.1 n))
    (mul_pos hε0 (endowment_pos M h _))

theorem ce_autarkyMix_le_resources {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ n, autarkyMix M T h (z.consumption h) ε n ≤ M.resources (T.shock n) := by
  intro n
  have hω : M.endowment h (T.shock n) ≤ M.resources (T.shock n) :=
    Finset.single_le_sum (fun j _ => (endowment_pos M j _).le) (Finset.mem_univ h)
  have h1 := mul_le_mul_of_nonneg_left (ce_consumption_le_resources M T hz h n)
    (sub_nonneg.mpr hε1)
  have h2 := mul_le_mul_of_nonneg_left hω hε0
  dsimp [autarkyMix]
  nlinarith

theorem autarkyMix_expenditure (h : H) (p c : J → ℝ) (ε : ℝ) (n : J) :
    p n * autarkyMix M T h c ε n =
      (1 - ε) * (p n * c n) + ε * (p n * M.endowment h (T.shock n)) := by
  dsimp [autarkyMix]
  ring

theorem ce_autarkyMix_wealth {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) (ε : ℝ) (v : J) :
    infiniteWealth M T h z.price (autarkyMix M T h (z.consumption h) ε) v =
      (1 - ε) * infiniteWealth M T h z.price (z.consumption h) v +
      ε * infiniteWealth M T h z.price (fun n => M.endowment h (T.shock n)) v := by
  classical
  have hc := (ce_surplus_summable M T hz h).indicator {n | T.toRootedTree.Ancestor v n}
  change Summable (fun n => if T.toRootedTree.Ancestor v n then
    z.price n * (z.consumption h n - M.floor h (T.shock n)) else 0) at hc
  have he : Summable (fun n => z.price n *
      (M.endowment h (T.shock n) - M.floor h (T.shock n))) := by
    simpa only [mul_sub] using (hz.2.2.2 h).1.2.2.1.sub (ce_floor_summable M T hz h)
  have he' := he.indicator {n | T.toRootedTree.Ancestor v n}
  change Summable (fun n => if T.toRootedTree.Ancestor v n then
    z.price n * (M.endowment h (T.shock n) - M.floor h (T.shock n)) else 0) at he'
  unfold infiniteWealth
  calc
    (∑' n, if T.toRootedTree.Ancestor v n then
      z.price n * (autarkyMix M T h (z.consumption h) ε n - M.floor h (T.shock n)) else 0) =
        ∑' n, ((1 - ε) * (if T.toRootedTree.Ancestor v n then
          z.price n * (z.consumption h n - M.floor h (T.shock n)) else 0) +
          ε * (if T.toRootedTree.Ancestor v n then
          z.price n * (M.endowment h (T.shock n) - M.floor h (T.shock n)) else 0)) := by
      apply tsum_congr
      intro n
      split_ifs <;> simp [autarkyMix] <;> ring
    _ = _ := by
      rw [Summable.tsum_add (hc.mul_left (1 - ε)) (he'.mul_left ε), tsum_mul_left, tsum_mul_left]

theorem ce_autarkyMix_feasible_of_lt_one {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z)
    (ha : Summable (discountProbability M T)) (h : H) (hg : M.gamma h < 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    HouseholdFeasible M T h z.price (autarkyMix M T h (z.consumption h) ε) := by
  have hpos := ce_autarkyMix_pos M T hz h hε0 hε1
  have hres := ce_autarkyMix_le_resources M T hz h hε0.le hε1
  have hus := realUtility_summable_bounded_of_lt_one M T ha h hg _ (fun n => (hpos n).le) hres
  have hs1 := (hz.2.2.2 h).1.2.1
  have hs2 := (hz.2.2.2 h).1.2.2.1
  have hpsum : Summable (fun n => z.price n * autarkyMix M T h (z.consumption h) ε n) := by
    simp_rw [autarkyMix_expenditure]
    exact (hs1.mul_left (1 - ε)).add (hs2.mul_left ε)
  refine ⟨fun n => (hpos n).le, hpsum, hs2, utility_summable_real M T h _ hpos hus, ?_, ?_⟩
  · simp_rw [autarkyMix_expenditure]
    rw [Summable.tsum_add (hs1.mul_left (1 - ε)) (hs2.mul_left ε), tsum_mul_left, tsum_mul_left]
    have hb := mul_le_mul_of_nonneg_left (hz.2.2.2 h).1.2.2.2.2.1 (sub_nonneg.mpr hε1)
    nlinarith
  · intro v hv
    rw [ce_autarkyMix_wealth M T hz h ε v]
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr hε1) ((hz.2.2.2 h).1.2.2.2.2.2 v hv))
      (mul_nonneg hε0.le ((ce_autarky_feasible M T hz ha h).2.2.2.2.2 v hv))

theorem ce_autarkyMix_utility_lower {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z)
    (ha : Summable (discountProbability M T)) (h : H) (hg : M.gamma h < 1)
    {n : J} (hn : z.consumption h n = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (1 - ε) * (∑' j, utilityWeight M T h j * realUtility (M.gamma h) (z.consumption h j)) +
      ε * (∑' j, utilityWeight M T h j * realUtility (M.gamma h) (M.endowment h (T.shock j))) +
      (utilityWeight M T h n * realUtility (M.gamma h) (M.endowment h (T.shock n))) *
        (Real.rpow ε (1 - M.gamma h) - ε) ≤
      ∑' j, utilityWeight M T h j * realUtility (M.gamma h)
        (autarkyMix M T h (z.consumption h) ε j) := by
  classical
  let f : J → ℝ := fun j => utilityWeight M T h j * realUtility (M.gamma h) (z.consumption h j)
  let g : J → ℝ := fun j => utilityWeight M T h j * realUtility (M.gamma h) (M.endowment h (T.shock j))
  let b : ℝ := g n * (Real.rpow ε (1 - M.gamma h) - ε)
  have hf : Summable f := realUtility_summable_bounded_of_lt_one M T ha h hg _
    (hz.2.2.2 h).1.1 (ce_consumption_le_resources M T hz h)
  have hg' : Summable g := summable_utilityWeight_shock M T ha h
    (fun s => realUtility (M.gamma h) (M.endowment h s))
  have hpos := ce_autarkyMix_pos M T hz h hε0 hε1
  have hmix := realUtility_summable_bounded_of_lt_one M T ha h hg _ (fun j => (hpos j).le)
    (ce_autarkyMix_le_resources M T hz h hε0.le hε1)
  have hp : ∀ j, (1 - ε) * f j + ε * g j + (if j = n then b else 0) ≤
      utilityWeight M T h j * realUtility (M.gamma h) (autarkyMix M T h (z.consumption h) ε j) := by
    intro j
    by_cases hjn : j = n
    · subst j
      simp only [if_pos rfl, f, g, b, hn, realUtility_zero_of_lt_one hg, mul_zero, zero_add,
        autarkyMix, realUtility_mul_of_lt_one hg hε0.le (endowment_pos M h _).le]
      simp only [if_true]
      ring_nf
      exact le_rfl
    · simp only [if_neg hjn, add_zero]
      have hc := realUtility_mix_lower (M.gamma_pos h) hg ((hz.2.2.2 h).1.1 j)
        (endowment_pos M h (T.shock j)).le hε0.le hε1
      have hmul := mul_le_mul_of_nonneg_left hc (utilityWeight_pos M T h j).le
      dsimp [f, g, autarkyMix]
      nlinarith
  have hsum := Summable.tsum_le_tsum hp
    (((hf.mul_left (1 - ε)).add (hg'.mul_left ε)).add (hasSum_ite_eq n b).summable) hmix
  rw [Summable.tsum_add ((hf.mul_left (1 - ε)).add (hg'.mul_left ε)) (hasSum_ite_eq n b).summable,
    Summable.tsum_add (hf.mul_left (1 - ε)) (hg'.mul_left ε),
    tsum_mul_left, tsum_mul_left, tsum_ite_eq] at hsum
  exact hsum

/-- For `0 < gamma < 1`, mixing with autarky is feasible. At any zero
consumption node, its gain contains `ε^(1-gamma)`, while the aggregate
concavity bound loses only order `ε`. Optimality therefore excludes zero. -/
theorem ce_consumption_pos_of_gamma_lt_one {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z)
    (ha : Summable (discountProbability M T)) (h : H) (hg : M.gamma h < 1) (n : J) :
    0 < z.consumption h n := by
  by_contra hn
  have hn0 : z.consumption h n = 0 := le_antisymm (not_lt.mp hn) ((hz.2.2.2 h).1.1 n)
  let U : ℝ := ∑' j, utilityWeight M T h j * realUtility (M.gamma h) (z.consumption h j)
  let V : ℝ := ∑' j, utilityWeight M T h j * realUtility (M.gamma h) (M.endowment h (T.shock j))
  let A : ℝ := utilityWeight M T h n * realUtility (M.gamma h) (M.endowment h (T.shock n))
  have hA : 0 < A := mul_pos (utilityWeight_pos M T h n)
    (realUtility_pos_of_lt_one hg (endowment_pos M h _))
  have hf := realUtility_summable_bounded_of_lt_one M T ha h hg _
    (hz.2.2.2 h).1.1 (ce_consumption_le_resources M T hz h)
  have hbound : ∀ ε : ℝ, 0 < ε → ε < 1 → Real.rpow ε (-M.gamma h) ≤ (U - V + A) / A := by
    intro ε hε0 hε1
    have hpos := ce_autarkyMix_pos M T hz h hε0 hε1.le
    have hmix := realUtility_summable_bounded_of_lt_one M T ha h hg _ (fun j => (hpos j).le)
      (ce_autarkyMix_le_resources M T hz h hε0.le hε1.le)
    have hmax := (hz.2.2.2 h).2 _ (ce_autarkyMix_feasible_of_lt_one M T hz ha h hg hε0 hε1.le)
    rw [lifetimeUtility_eq_real M T h _ hpos hmix,
      lifetimeUtility_eq_real_nonneg_of_lt_one M T h hg _ (hz.2.2.2 h).1.1 hf,
      EReal.coe_le_coe_iff] at hmax
    have hlower := ce_autarkyMix_utility_lower M T hz ha h hg hn0 hε0 hε1.le
    have hineq : (1 - ε) * U + ε * V + A * (Real.rpow ε (1 - M.gamma h) - ε) ≤ U :=
      hlower.trans hmax
    have hpower : Real.rpow ε (1 - M.gamma h) = ε * Real.rpow ε (-M.gamma h) := by
      change ε ^ (1 - M.gamma h) = ε * ε ^ (-M.gamma h)
      rw [sub_eq_add_neg, Real.rpow_add hε0, Real.rpow_one]
    rw [hpower] at hineq
    apply (le_div_iff₀ hA).mpr
    have hεineq : ε * (Real.rpow ε (-M.gamma h) * A) ≤ ε * (U - V + A) := by nlinarith
    exact (mul_le_mul_left hε0).mp hεineq
  have hlarge : ∀ᶠ ε : ℝ in 𝓝[>] 0, (U - V + A) / A < Real.rpow ε (-M.gamma h) :=
    (tendsto_rpow_neg_nhdsGT_zero (M.gamma_pos h)).eventually (eventually_gt_atTop _)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono inf_le_left
  have hpositive : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε0, hε1, hεlarge⟩ := (hpositive.and (hsmall.and hlarge)).exists
  exact (not_lt_of_ge (hbound ε hε0 hε1)) hεlarge

/-- Strict positivity follows from CE optimality for every risk aversion
exponent allowed by the primitive economy. -/
theorem ce_consumption_pos {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) (n : J) : 0 < z.consumption h n := by
  have ha := TreeProbability.discountProbability_summable M T
  by_cases hg : M.gamma h < 1
  · exact ce_consumption_pos_of_gamma_lt_one M T hz ha h hg n
  · exact ce_consumption_pos_of_one_le_gamma M T hz ha h (not_lt.mp hg) n

theorem ce_realUtility_summable {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) :
    Summable (fun n => utilityWeight M T h n * realUtility (M.gamma h) (z.consumption h n)) :=
  ce_realUtility_summable_of_pos M T hz (TreeProbability.discountProbability_summable M T) h
    (ce_consumption_pos M T hz h)

theorem ce_nodeQ_antitone_from_primitives {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) {n : J} (hn : n ≠ T.root) :
    nodeQ M T z n h ≤ nodeQ M T z (T.parent n) h :=
  ce_nodeQ_antitone M T hz h (ce_consumption_pos M T hz h) (ce_realUtility_summable M T hz h) hn

theorem ce_nodeQ_complementary_from_primitives {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) {n : J} (hn : n ≠ T.root) :
    (nodeQ M T z (T.parent n) h - nodeQ M T z n h) *
      infiniteWealth M T h z.price (z.consumption h) n = 0 :=
  ce_nodeQ_complementary M T hz h (ce_consumption_pos M T hz h) (ce_realUtility_summable M T hz h) hn

theorem ce_nodeQ_pos_from_primitives {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) (n : J) : 0 < nodeQ M T z n h :=
  div_pos (mul_pos (utilityWeight_pos M T h n)
    (Real.rpow_pos_of_pos (ce_consumption_pos M T hz h n) _)) (hz.1 n)

theorem ce_nodeWeights_valid_from_primitives [Nonempty H] {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (n : J) : nodeWeights M T z n ∈ (WeightDomain : Set (H → ℝ)) :=
  normalizedInverse_mem _ (fun h => ce_nodeQ_pos_from_primitives M T hz h n)

end Economy
end MarkovEquilibrium.Regularity
