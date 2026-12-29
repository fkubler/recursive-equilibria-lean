import MarkovEquilibrium.SignedCE
import MarkovEquilibrium.FiniteOptimality
import MarkovEquilibrium.InfiniteAdjoint
/-! The supporting inequality (22) on an infinite tree, including zero-consumption
alternative plans. This is the sufficiency direction of the household problem. -/
noncomputable section
open scoped BigOperators Topology
open Classical Filter
namespace MarkovEquilibrium.PaperCE
open Model Compatibility Regularity Continuation PrimitiveBounds InfiniteAdjoint FinitePrimitives

variable {J : Type*} (T : RootedTree J)

theorem local_weighted_inequality (q d : J → ℝ)
    (hqpos : ∀ n, 0 < q n)
    (hq : ∀ n, n ≠ T.root → q n ≤ q (T.parent n))
    (hd : Summable d)
    (hcomp : ∀ n, n ≠ T.root →
      (q (T.parent n) - q n) *
        (∑' k, if T.Ancestor n k then d k else 0) ≥ 0)
    (origin : J) :
    (Summable (fun n => if T.Ancestor origin n then q n * d n else 0)) ∧
    q origin * (∑' n, if T.Ancestor origin n then d n else 0) ≥
      ∑' n, if T.Ancestor origin n then q n * d n else 0 := by
  let v := localIncrement T q origin
  have hv : ∀ n, 0 ≤ v n := localIncrement_nonneg T q hq origin
  have hat : ∀ n k, 0 ≤ ancestorTerm T v n k := by
    intro n k
    unfold ancestorTerm
    split_ifs
    · exact hv k
    · rfl
  have hnorm : ∀ n k, ‖d n * ancestorTerm T v n k‖ =
      ‖d n‖ * ancestorTerm T v n k := by
    intro n k
    rw [norm_mul, Real.norm_of_nonneg (hat n k)]
  have hrows : ∀ n, Summable (fun k => ‖d n * ancestorTerm T v n k‖) := by
    intro n
    simp_rw [hnorm]
    exact (ancestorTerm_summable T v n).mul_left _
  have hrowsum : ∀ n, (∑' k, ‖d n * ancestorTerm T v n k‖) =
      ‖d n‖ * ancestorTotal T v n := by
    intro n
    simp_rw [hnorm]
    exact tsum_mul_left
  have hrowbound : ∀ n, (∑' k, ‖d n * ancestorTerm T v n k‖) ≤
      q origin * ‖d n‖ := by
    intro n
    rw [hrowsum, mul_comm (q origin)]
    exact mul_le_mul_of_nonneg_left (local_ancestorTotal_le T q hqpos origin n)
      (norm_nonneg _)
  have hdouble_norm : Summable
      (fun nk : J × J => ‖d nk.1 * ancestorTerm T v nk.1 nk.2‖) := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨hrows, ?_⟩
    exact Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun _ => norm_nonneg _))
      hrowbound (hd.norm.mul_left (q origin))
  have hdouble : Summable (fun nk : J × J => d nk.1 * ancestorTerm T v nk.1 nk.2) :=
    hdouble_norm.of_norm
  have hcol : ∀ k, (∑' n, d n * ancestorTerm T v n k) ≥ 0 := by
    intro k
    have he : ∀ n, d n * ancestorTerm T v n k =
        v k * (if T.Ancestor k n then d n else 0) := by
      intro n
      unfold ancestorTerm
      split_ifs <;> ring
    simp_rw [he]
    rw [tsum_mul_left]
    by_cases hk : k = T.root
    · subst k
      simp [v, localIncrement_root]
    · unfold v localIncrement
      split_ifs
      · simp
      · exact hcomp k hk
      · simp
  have hzero : (∑' n, d n * ancestorTotal T v n) ≥ 0 := by
    calc
      (∑' n, d n * ancestorTotal T v n) =
          ∑' n, ∑' k, d n * ancestorTerm T v n k := by
        apply tsum_congr
        intro n
        exact (tsum_mul_left).symm
      _ = ∑' k, ∑' n, d n * ancestorTerm T v n k := hdouble.tsum_comm.symm
      _ ≥ 0 := tsum_nonneg hcol
  have hw : Summable (fun n => if T.Ancestor origin n then q n * d n else 0) := by
    apply Summable.of_norm_bounded (fun n => q origin * ‖d n‖) (hd.norm.mul_left (q origin))
    intro n
    split_ifs with ha
    · rw [norm_mul, Real.norm_of_nonneg (hqpos n).le]
      exact mul_le_mul_of_nonneg_right (q_le_of_ancestor T q hq ha) (norm_nonneg _)
    · simpa only [norm_zero] using mul_nonneg (hqpos origin).le (norm_nonneg (d n))
  refine ⟨hw, ?_⟩
  have he : ∀ n, d n * ancestorTotal T v n =
      q origin * (if T.Ancestor origin n then d n else 0) -
        (if T.Ancestor origin n then q n * d n else 0) := by
    intro n
    rw [ancestorTotal_localIncrement]
    split_ifs <;> ring
  simp_rw [he] at hzero
  rw [Summable.tsum_sub ((masked_summable T d hd origin).mul_left _) hw,
    tsum_mul_left] at hzero
  linarith


variable {H S : Type*} [Fintype H] [Fintype S] [Countable J]
variable {M : Economy H S} {U : EventTree M J} {μ : H → ℝ} {z : AllocationPrices H J}

theorem actual_utility_sum (hz : InnerConfiguration M U μ z) (h : H) :
    Summable (fun n => utilityWeight M U h n * realUtility (M.gamma h) (z.consumption h n)) := by
  let g := realUtility (M.gamma h)
  let l := uniformConsumptionFloor M h
  let b := resourceCap M
  have hs := summable_utilityWeight_shock M U (TreeProbability.discountProbability_summable M U)
    h (fun _ => |g l| + |g b|)
  apply Summable.of_norm_bounded _ hs
  intro n
  rw [norm_mul,Real.norm_of_nonneg (utilityWeight_pos M U h n).le,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (utilityWeight_pos M U h n).le
  have hl : g l ≤ g (z.consumption h n) := (realUtility_strictMonoOn _).monotoneOn
    (uniformConsumptionFloor_pos M h) (hz.consumption_pos h n) (inner_consumption_uniform_lower hz h n)
  have hu : g (z.consumption h n) ≤ g b := (realUtility_strictMonoOn _).monotoneOn
    (hz.consumption_pos h n) (resourceCap_pos M)
    ((hz.consumption_le_resources h n).trans (resources_le_cap M _))
  change |g (z.consumption h n)| ≤ |g l| + |g b|
  exact abs_le.mpr ⟨by linarith [neg_le_abs (g l), abs_nonneg (g b)],
    by linarith [le_abs_self (g b), abs_nonneg (g l)]⟩

theorem value_sum (hz : InnerConfiguration M U μ z) (h : H) :
    Summable (fun n => z.price n * z.consumption h n) :=
  Summable.of_nonneg_of_le (fun n => (mul_pos (hz.price_pos n) (hz.consumption_pos h n)).le)
    (fun n => mul_le_mul_of_nonneg_left (hz.consumption_le_resources h n) (hz.price_pos n).le)
    hz.finite_present_value

theorem weighted_tangent {a g x y : ℝ} (ha : 0 < a) (hg : 0 < g) (hx : 0 < x) (hy : 0 ≤ y) :
    (a : EReal) * utility g y ≤
      ((a * realUtility g x + a * x ^ (-g) * (y - x) : ℝ) : EReal) := by
  by_cases h : g < 1 ∨ 0 < y
  · have hye : utility g y = (realUtility g y : EReal) :=
      h.elim (fun h1 => utility_eq_real_of_lt_one h1 hy) (fun h1 => utility_eq_real h1)
    rw [hye, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    simpa only [mul_add, mul_assoc] using
      mul_le_mul_of_nonneg_left (realUtility_tangent hg hx hy h) ha.le
  push_neg at h
  have hy0 := le_antisymm h.2 hy
  simp [hy0,utility,not_lt.mpr h.1,EReal.coe_mul_bot_of_pos ha]

/-- Complementarity on the candidate, feasibility of the alternative, and
absolute expenditure summability imply the supporting budget inequality. -/
theorem supporting_budget (hz : InnerConfiguration M U μ z) (h : H)
    (hbudget : (∑' n, z.price n * z.consumption h n) =
      ∑' n, z.price n * M.endowment h (U.shock n))
    (d : J → ℝ) (hd : HouseholdFeasible M U h z.price d) :
    let D := fun n => z.price n * (d n - z.consumption h n)
    Summable (fun n => nodeQ M U z n h * D n) ∧
      (∑' n, nodeQ M U z n h * D n) ≤ 0 := by
  let D := fun n => z.price n * (d n - z.consumption h n)
  have hD : Summable D := by simpa only [D,mul_sub] using hd.2.1.sub (value_sum hz h)
  have hsum : ∑' n, D n ≤ 0 := by
    simp only [D,mul_sub]
    rw [hd.2.1.tsum_sub (value_sum hz h), hbudget]
    exact sub_nonpos.mpr hd.2.2.2.2.1
  have hle := local_weighted_inequality U.toRootedTree (fun n => nodeQ M U z n h) D
    (inner_nodeQ_pos hz h) (inner_nodeQ_antitone hz h) hD (fun n hn => ?_) U.root
  · simp only [TreeProbability.root_ancestor M U, if_true] at hle
    exact ⟨hle.1,hle.2.trans (mul_nonpos_of_nonneg_of_nonpos
      (inner_nodeQ_pos hz h U.root).le hsum)⟩
  · have hc := hz.complementarity h n
    simp only [incomingQ,if_neg hn] at hc
    have hf := hd.2.2.2.2.2 n hn
    have ha : infiniteWealth M U h z.price d n =
        (∑' k, if U.toRootedTree.Ancestor n k then D k else 0) +
          infiniteWealth M U h z.price (z.consumption h) n := by
      unfold infiniteWealth
      have hm := masked_summable U.toRootedTree D hD n
      have hg := masked_summable U.toRootedTree _ (inner_surplus_summable hz h) n
      rw [← hm.tsum_add hg]
      apply tsum_congr
      intro k
      dsimp [D]; split_ifs <;> ring
    rw [ha] at hf
    have hm := mul_nonneg (sub_nonneg.mpr (inner_nodeQ_antitone hz h n hn)) hf
    rw [mul_add, hc,add_zero] at hm
    exact hm

/-- Infinite-dimensional KKT sufficiency for the actual CE household, with
no multiplier restriction at the artificial root. Paper equation (22). -/
theorem equilibrium_of_balanced_inner (hz : InnerConfiguration M U μ z)
    (hb : ∀ h, (∑' n, z.price n * z.consumption h n) =
      ∑' n, z.price n * M.endowment h (U.shock n)) :
    Equilibrium M U z := by
  apply (equilibrium_iff M U).mpr
  refine ⟨hz.price_pos,hz.finite_present_value,hz.clearing,?_⟩
  intro h
  have hu := actual_utility_sum hz h
  refine ⟨⟨fun n => (hz.consumption_pos h n).le, value_sum hz h,
    price_endowment M U _ hz.price_pos hz.finite_present_value h,
    utility_summable_real M U h _ (hz.consumption_pos h) hu, (hb h).le,
    fun v _ => hz.wealth_nonneg h v⟩,?_⟩
  intro d hd
  obtain ⟨hs,hi⟩ := supporting_budget hz h (hb h) d hd
  rw [lifetimeUtility_eq_real M U h _ (hz.consumption_pos h) hu]
  apply le_trans (b := ((∑' n, (utilityWeight M U h n *
    realUtility (M.gamma h) (z.consumption h n) +
    nodeQ M U z n h * (z.price n * (d n - z.consumption h n))) : ℝ) : EReal))
  · apply le_of_tendsto_of_tendsto' hd.2.2.2.1.hasSum
      ((hu.add hs).hasSum.map realToEReal realToEReal_continuous)
    intro I
    apply Finset.sum_le_sum
    intro n _
    have ht := weighted_tangent (utilityWeight_pos M U h n) (M.gamma_pos h)
      (hz.consumption_pos h n) (hd.1 n)
    apply ht.trans
    change _ ≤ ((_ + nodeQ M U z n h * (z.price n * (d n - z.consumption h n)) : ℝ) : EReal)
    apply EReal.coe_le_coe_iff.mpr
    apply le_of_eq
    unfold nodeQ
    field_simp [(hz.price_pos n).ne']
    ring
  · rw [hu.tsum_add hs, EReal.coe_le_coe_iff]
    exact add_le_of_nonpos_right hi



theorem equilibrium_of_zero_net (hz : InnerConfiguration M U μ z)
    (hb : ∀ h, (∑' n, z.price n * (z.consumption h n - M.endowment h (U.shock n))) = 0) :
    Equilibrium M U z := by
  apply equilibrium_of_balanced_inner hz
  intro h
  have hi := hb h
  simp only [mul_sub] at hi
  rw [(value_sum hz h).tsum_sub (price_endowment M U _ hz.price_pos hz.finite_present_value h)] at hi
  exact sub_eq_zero.mp hi
end MarkovEquilibrium.PaperCE
