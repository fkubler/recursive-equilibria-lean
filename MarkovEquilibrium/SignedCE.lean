import MarkovEquilibrium.Regularity
import MarkovEquilibrium.Continuation
import MarkovEquilibrium.UniformTightness

/-!
# Theorem 1(b). Automatic finite present value

Net constraints are inequalities for unordered sums. They allow infinite
slack, without ever evaluating a divergent real series by Lean's default
zero. If the pledgeable income of one household had infinite price mass,
it could demand aggregate resources plus one on any finite set, and its
nonpledgeable endowment everywhere else. The limit contradicts optimality.
-/
noncomputable section
open scoped BigOperators Topology
open Filter Classical

namespace MarkovEquilibrium.PaperCE
open Model Compatibility Regularity Continuation UniformTightness PrimitiveBounds

variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]

/-- Unordered signed series ≤ 0, including a sum of minus infinity.
Equivalently the net of finite partial sums eventually stays below
each strictly positive tolerance. This excludes indefinite infinity minus infinity. -/
def NetLE (d : J → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ I : Finset J in atTop, ∑ i ∈ I, d i ≤ ε

theorem netLE_iff {d : J → ℝ} (hd : Summable d) :
    NetLE d ↔ ∑' n, d n ≤ 0 := by
  constructor
  · intro h
    by_contra! hx
    obtain ⟨r,hr,hr'⟩ := exists_between hx
    obtain ⟨I,hI,hI'⟩ := ((h r hr).and (hd.hasSum.eventually (lt_mem_nhds hr'))).exists
    exact (not_lt_of_ge hI) hI'
  · intro h ε he
    exact (hd.hasSum.eventually (gt_mem_nhds (h.trans_lt he))).mono (fun _ hi => le_of_lt hi)

theorem netLE_nonpos {d : J → ℝ} (hd : ∀ n, d n ≤ 0) : NetLE d :=
  fun _ he => Eventually.of_forall (fun _ =>
    (Finset.sum_nonpos (fun i _ => hd i)).trans he.le)

theorem infinite_income {f g : J → ℝ} (hf : ∀ n, 0 ≤ f n) (hn : ¬Summable f)
    (hg : Summable g) : NetLE (fun n => g n - f n) := by
  intro ε he
  have hu : ∃ I : Finset J, ∑' n, ‖g n‖ < ∑ i ∈ I, f i := by
    by_contra! hh
    exact hn (summable_of_sum_le hf hh)
  obtain ⟨I,hI⟩ := hu
  filter_upwards [eventually_ge_atTop I] with K hK
  rw [Finset.sum_sub_distrib]
  have hk := Finset.sum_le_sum_of_subset_of_nonneg hK (fun j _ _ => hf j)
  have hb := hg.norm.sum_le_tsum K (fun i _ => norm_nonneg _)
  have hc : ∑ i ∈ K, g i ≤ ∑ i ∈ K, ‖g i‖ :=
    Finset.sum_le_sum (fun i _ => le_trans (le_abs_self _) (Real.norm_eq_abs _).ge)
  linarith

variable (M : Economy H S) (T : EventTree M J)

/-- Definition 1, using signed net trades even at nonsummable prices. -/
structure SignedFeasible (h : H) (p c : J → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ c n
  utility_sum : Summable (fun n => (utilityWeight M T h n : EReal) * utility (M.gamma h) (c n))
  budget : NetLE (fun n => p n * (c n - M.endowment h (T.shock n)))
  floors : ∀ v, v ≠ T.root → NetLE (fun n =>
    -(if T.toRootedTree.Ancestor v n then p n * (c n - M.floor h (T.shock n)) else 0))

structure Equilibrium (z : AllocationPrices H J) : Prop where
  positive : ∀ n, 0 < z.price n
  consumption_pos : ∀ h n, 0 < z.consumption h n
  clears : ∀ n, ∑ h, z.consumption h n = M.resources (T.shock n)
  feasible : ∀ h, SignedFeasible M T h z.price (z.consumption h)
  optimal : ∀ h other, SignedFeasible M T h z.price other →
    lifetimeUtility M T h other ≤ lifetimeUtility M T h (z.consumption h)

theorem feasible_iff (h : H) (p c : J → ℝ)
    (hp : ∀ n, 0 < p n) (he : Summable (fun n => p n * M.endowment h (T.shock n))) :
    SignedFeasible M T h p c ↔ HouseholdFeasible M T h p c := by
  have hf : Summable (fun n => p n * M.floor h (T.shock n)) := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (hp n).le (M.floor_pos h _).le)
      (fun n => ?_) he
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (M.pledgeable_nonneg h _)) (hp n).le
  have hb (hc : Summable (fun n => p n * c n)) :
      NetLE (fun n => p n * (c n - M.endowment h (T.shock n))) ↔
      (∑' n, p n * c n) ≤ ∑' n, p n * M.endowment h (T.shock n) := by
    simp_rw [mul_sub]
    rw [netLE_iff (hc.sub he), hc.tsum_sub he, sub_nonpos]
  have hw (hc : Summable (fun n => p n * c n)) (v : J) :
      NetLE (fun n => -(if T.toRootedTree.Ancestor v n then
        p n * (c n - M.floor h (T.shock n)) else 0)) ↔ 0 ≤ infiniteWealth M T h p c v := by
    have hs : Summable (fun n => if T.toRootedTree.Ancestor v n then
        p n * (c n - M.floor h (T.shock n)) else 0) := by
      simpa only [Set.indicator, Set.mem_setOf_eq, mul_sub] using
        (hc.sub hf).indicator {n | T.toRootedTree.Ancestor v n}
    rw [netLE_iff hs.neg, tsum_neg, neg_nonpos]
    rfl
  constructor
  · intro ha
    obtain ⟨I,hI⟩ := eventually_atTop.1 (ha.budget 1 one_pos)
    have hn : ∀ n, 0 ≤ p n * c n := fun n => mul_nonneg (hp n).le (ha.nonneg n)
    have hc : Summable (fun n => p n * c n) := by
      apply summable_of_sum_le hn (c := 1 + ∑' n, p n * M.endowment h (T.shock n))
      intro F
      have hb' := hI (I ∪ F) Finset.subset_union_left
      simp only [mul_sub, Finset.sum_sub_distrib] at hb'
      have h1 := he.sum_le_tsum (I ∪ F) (fun n _ => (mul_pos (hp n) (endowment_pos M h _)).le)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_right (s₁ := I) (s₂ := F))
        (fun n _ _ => hn n)).trans (by linarith)
    exact ⟨ha.nonneg, hc, he, ha.utility_sum, (hb hc).mp ha.budget,
      fun v hv => (hw hc v).mp (ha.floors v hv)⟩
  · rintro ⟨hn,hc,_,hu,hb',hw'⟩
    exact ⟨hn,hu,(hb hc).mpr hb',fun v hv => (hw hc v).mpr (hw' v hv)⟩

theorem price_endowment (p : J → ℝ) (hp : ∀ n, 0 < p n)
    (hpv : Summable (fun n => p n * M.resources (T.shock n))) (h : H) :
    Summable (fun n => p n * M.endowment h (T.shock n)) :=
  Summable.of_nonneg_of_le (fun n => (mul_pos (hp n) (endowment_pos M h _)).le)
    (fun n => mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ =>
      (endowment_pos M i (T.shock n)).le) (Finset.mem_univ h)) (hp n).le) hpv

theorem patch_sum (a b : J → ℝ) (hb : Summable b) (I : Finset J) :
    Summable (fun n => if n ∈ I then a n else b n) ∧
    (∑' n, if n ∈ I then a n else b n) = (∑ n ∈ I, (a n - b n)) + ∑' n, b n := by
  let d := fun n => if n ∈ I then a n - b n else 0
  have hd : ∀ n ∉ I, d n = 0 := fun n h => if_neg h
  have hs := summable_of_ne_finset_zero hd
  have he : (fun n => if n ∈ I then a n else b n) = fun n => d n + b n := by
    funext n; dsimp [d]; split_ifs <;> ring
  rw [he, hs.tsum_add hb, tsum_eq_sum hd]
  refine ⟨hs.add hb, ?_⟩
  congr 1
  exact Finset.sum_congr rfl (fun i hi => if_pos hi)

/-- A household with infinite pledgeable income has no optimum at a clearing allocation. -/
theorem pledgeable_summable {z : AllocationPrices H J} (hz : Equilibrium M T z) (h : H) :
    Summable (fun n => z.price n * M.pledgeable h (T.shock n)) := by
  by_contra hn
  let A := fun n => M.resources (T.shock n) + 1
  let B := fun n => M.resources (T.shock n)
  let e := fun n => M.floor h (T.shock n)
  let u := fun (n : J) (x : ℝ) => utilityWeight M T h n * realUtility (M.gamma h) x
  let a := fun n => u n (A n)
  let b := fun n => u n (B n)
  let g := fun n => u n (e n)
  have ha : Summable a := summable_utilityWeight_shock M T
    (TreeProbability.discountProbability_summable M T) h (fun s => realUtility (M.gamma h) (M.resources s + 1))
  have hb : Summable b := summable_utilityWeight_shock M T
    (TreeProbability.discountProbability_summable M T) h (fun s => realUtility (M.gamma h) (M.resources s))
  have hg : Summable g := summable_utilityWeight_shock M T
    (TreeProbability.discountProbability_summable M T) h (fun s => realUtility (M.gamma h) (M.floor h s))
  have heA : ∀ n, e n ≤ A n := fun n =>
    (floor_le_resources M h _).trans (le_add_of_nonneg_right zero_le_one)
  have hBA : ∀ n, b n < a n := fun n => mul_lt_mul_of_pos_left
    (realUtility_strictMonoOn _ (resources_pos M h (T.shock n))
      (show 0 < A n from (M.floor_pos h _).trans_le (heA n))
      (lt_add_one _)) (utilityWeight_pos M T h n)
  have hlt := hb.tsum_lt_tsum (fun n => (hBA n).le) (hBA T.root) ha
  have hc : lifetimeUtility M T h (z.consumption h) ≤ ((∑' n, b n : ℝ) : EReal) := by
    apply le_of_tendsto_of_tendsto' (hz.feasible h).utility_sum.hasSum
      (hb.hasSum.map realToEReal realToEReal_continuous)
    intro I
    apply Finset.sum_le_sum
    intro i _
    change _ ≤ (b i : EReal)
    rw [utility_eq_real (hz.consumption_pos h i), ← EReal.coe_mul, EReal.coe_le_coe_iff]
    apply mul_le_mul_of_nonneg_left _ (utilityWeight_pos M T h i).le
    apply (realUtility_strictMonoOn _).monotoneOn (hz.consumption_pos h i) (resources_pos M h _)
    rw [← hz.clears i]
    exact Finset.single_le_sum (fun j _ => (hz.consumption_pos j i).le) (Finset.mem_univ h)
  have hdiff : (∑' n, b n) - (∑' n, g n) < ∑' n, (a n - g n) := by
    rw [ha.tsum_sub hg]; exact sub_lt_sub_right hlt _
  obtain ⟨I,hI⟩ := ((ha.sub hg).hasSum.eventually (lt_mem_nhds hdiff)).exists
  let d := fun n => if n ∈ I then A n else e n
  have he : ∀ n, e n ≤ d n := fun n => by
    dsimp [d]; split_ifs; exact heA n; rfl
  have hd : ∀ n, 0 < d n := fun n => (M.floor_pos h _).trans_le (he n)
  have hid : (fun n => u n (d n)) = (fun n => if n ∈ I then a n else g n) := by
    funext n; dsimp [d,a,g]; split_ifs <;> rfl
  have hs : Summable (fun n => u n (d n)) := hid.symm ▸ (patch_sum a g hg I).1
  have hf : SignedFeasible M T h z.price d := by
    refine ⟨fun n => (hd n).le,utility_summable_real M T h d hd hs, ?_, ?_⟩
    · have hr : Summable (fun n => z.price n * (d n - e n)) := by
        apply summable_of_ne_finset_zero (s := I)
        intro n hi
        simp [d, hi]
      have hi := infinite_income (fun n => mul_nonneg (hz.positive n).le
        (M.pledgeable_nonneg h (T.shock n))) hn hr
      simpa only [Economy.endowment, e, ← mul_sub, sub_add_eq_sub_sub] using hi
    · intro v _
      apply netLE_nonpos
      intro n
      apply neg_nonpos.mpr
      split_ifs
      · exact mul_nonneg (hz.positive n).le (sub_nonneg.mpr (he n))
      · rfl
  have ho := (hz.optimal h d hf).trans hc
  rw [lifetimeUtility_eq_real M T h d hd hs, EReal.coe_le_coe_iff] at ho
  change (∑' n, u n (d n)) ≤ _ at ho
  rw [hid,(patch_sum a g hg I).2] at ho
  exact (not_lt_of_ge (le_sub_iff_add_le.mpr ho)) hI

/-- Theorem 1(b). No price summability or income summability in the hypothesis. -/
theorem automatic_present_value {z : AllocationPrices H J} (hz : Equilibrium M T z) :
    Summable (fun n => z.price n * M.resources (T.shock n)) := by
  have hs : Summable (fun n => z.price n * M.slack (T.shock n)) := by
    simp only [Economy.slack, Finset.mul_sum]
    exact summable_sum (fun h _ => pledgeable_summable M T hz h)
  have hps : Summable z.price := by
    apply Summable.of_nonneg_of_le (fun n => (hz.positive n).le) _
      (hs.div_const (slackFloor M))
    intro n
    exact (le_div_iff₀ (slackFloor_pos M)).mpr
      (mul_le_mul_of_nonneg_left (slackFloor_le M _) (hz.positive n).le)
  exact Summable.of_nonneg_of_le
    (fun n => mul_nonneg (hz.positive n).le (resources_nonneg M _))
    (fun n => mul_le_mul_of_nonneg_left (resources_le_cap M _) (hz.positive n).le)
    (hps.mul_right (resourceCap M))

/-- The signed definition and the summable representation used by the
continuation proofs specify exactly the same competitive equilibria. -/
theorem equilibrium_iff {z : AllocationPrices H J} :
    Equilibrium M T z ↔ CompetitiveEquilibrium M T z := by
  constructor
  · intro h
    have hv := automatic_present_value M T h
    have hi := fun i => price_endowment M T z.price h.positive hv i
    exact ⟨h.positive,hv,h.clears, fun i =>
      ⟨(feasible_iff M T i _ _ h.positive (hi i)).mp (h.feasible i),
       fun d hd => h.optimal i d ((feasible_iff M T i _ _ h.positive (hi i)).mpr hd)⟩⟩
  · intro h
    have hi := fun i => price_endowment M T z.price h.1 h.2.1 i
    exact ⟨h.1, ce_consumption_pos M T h, h.2.2.1,
      fun i => (feasible_iff M T i _ _ h.1 (hi i)).mpr (h.2.2.2 i).1,
      fun i d hd => (h.2.2.2 i).2 d ((feasible_iff M T i _ _ h.1 (hi i)).mp hd)⟩

end MarkovEquilibrium.PaperCE

