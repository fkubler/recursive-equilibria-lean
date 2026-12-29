import MarkovEquilibrium.Continuation
import MarkovEquilibrium.TreeProbability
import MarkovEquilibrium.Tree

/-!
# Subtree present-value accounting from the event-tree primitives

All recursions below are derived from the actual descendant sets and their
absolutely convergent monetary flows. No Bellman or accounting identity is
postulated.
-/

noncomputable section
open scoped BigOperators

namespace MarkovEquilibrium.ContinuationAccounting
open Model Continuation Classical

variable {H S J : Type*} [Fintype H] [Fintype S]
variable (M : Economy H S) (T : EventTree M J)

theorem ancestor_of_child_ancestor {v m n : J}
    (hm : m ∈ T.children v) (ha : T.toRootedTree.Ancestor m n) :
    T.toRootedTree.Ancestor v n := by
  obtain ⟨k, hk, heq⟩ := ha
  have hm' := (T.child_iff v m).mp hm
  have hd := TreeProbability.depth_iterate M T k n
  rw [heq] at hd
  have hdm : 0 < T.depth m := by
    by_contra hn
    exact hm'.1 (T.depth_eq_zero m (by omega))
  refine ⟨k + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply', heq, hm'.2]

theorem child_ancestor_unique {v m k n : J}
    (hm : m ∈ T.children v) (hk : k ∈ T.children v)
    (ham : T.toRootedTree.Ancestor m n) (hak : T.toRootedTree.Ancestor k n) : m = k := by
  obtain ⟨i, hi, hei⟩ := ham
  obtain ⟨j, hj, hej⟩ := hak
  have hm' := (T.child_iff v m).mp hm
  have hk' := (T.child_iff v k).mp hk
  have hdm := T.depth_parent m hm'.1
  have hdk := T.depth_parent k hk'.1
  rw [hm'.2] at hdm
  rw [hk'.2] at hdk
  have hdi := TreeProbability.depth_iterate M T i n
  have hdj := TreeProbability.depth_iterate M T j n
  rw [hei] at hdi
  rw [hej] at hdj
  have hij : i = j := by omega
  exact hei.symm.trans (hij ▸ hej)

theorem exists_child_ancestor {v n : J} (ha : T.toRootedTree.Ancestor v n) (hn : n ≠ v) :
    ∃ m, m ∈ T.children v ∧ T.toRootedTree.Ancestor m n := by
  obtain ⟨k, hk, heq⟩ := ha
  cases k with
  | zero => exact False.elim (hn heq)
  | succ k =>
    let m := (T.parent^[k]) n
    have hd := TreeProbability.depth_iterate M T k n
    have hm : m ≠ T.root := by
      intro he
      change T.depth m = T.depth n - k at hd
      rw [he, T.depth_root] at hd
      omega
    have hpm : T.parent m = v := by
      simpa only [Function.iterate_succ_apply'] using heq
    exact ⟨m, (T.child_iff v m).mpr ⟨hm, hpm⟩, k, by omega, rfl⟩

/-- Descendants consist of the node itself and the disjoint descendant sets
of its children. This is the corresponding pointwise indicator identity. -/
theorem descendant_indicator_split (f : J → ℝ) (v n : J) :
    (if T.toRootedTree.Ancestor v n then f n else 0) =
      (if n = v then f v else 0) +
        ∑ m ∈ T.children v, if T.toRootedTree.Ancestor m n then f n else 0 := by
  classical
  by_cases hnv : n = v
  · subst n
    rw [if_pos (Compatibility.ancestor_self T.toRootedTree v), if_pos rfl]
    have hsum : (∑ m ∈ T.children v,
        if T.toRootedTree.Ancestor m v then f v else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hm' := (T.child_iff v m).mp hm
      have hna := Compatibility.not_ancestor_parent T.toRootedTree hm'.1
      rw [hm'.2] at hna
      exact if_neg hna
    rw [hsum, add_zero]
  · rw [if_neg hnv, zero_add]
    by_cases ha : T.toRootedTree.Ancestor v n
    · rw [if_pos ha]
      obtain ⟨m, hm, ham⟩ := exists_child_ancestor M T ha hnv
      rw [Finset.sum_eq_single_of_mem m hm]
      · exact (if_pos ham).symm
      · intro k hk hkm
        have hnak : ¬ T.toRootedTree.Ancestor k n := by
          intro hak
          exact hkm (child_ancestor_unique M T hk hm hak ham)
        exact if_neg hnak
    · rw [if_neg ha]
      symm
      apply Finset.sum_eq_zero
      intro m hm
      exact if_neg (fun ham => ha (ancestor_of_child_ancestor M T hm ham))

def subtreeFlow (f : J → ℝ) (v : J) : ℝ := by
  classical
  exact ∑' n, if T.toRootedTree.Ancestor v n then f n else 0

theorem subtreeFlow_summable {f : J → ℝ} (hf : Summable f) (v : J) :
    Summable (fun n => if T.toRootedTree.Ancestor v n then f n else 0) := by
  classical
  simpa only [Set.indicator, Set.mem_setOf_eq] using
    hf.indicator {n | T.toRootedTree.Ancestor v n}

/-- Subtree accounting for every absolutely summable signed flow. -/
theorem subtreeFlow_split {f : J → ℝ} (hf : Summable f) (v : J) :
    subtreeFlow M T f v = f v + ∑ m ∈ T.children v, subtreeFlow M T f m := by
  classical
  have hchildren : ∀ m ∈ T.children v,
      Summable (fun n => if T.toRootedTree.Ancestor m n then f n else 0) :=
    fun m _ => subtreeFlow_summable M T hf m
  have hsingle : Summable (fun n => if n = v then f v else 0) :=
    (hasSum_ite_eq v (f v)).summable
  have hchildsum : Summable (fun n => ∑ m ∈ T.children v,
      if T.toRootedTree.Ancestor m n then f n else 0) :=
    (hasSum_sum (fun m hm => (hchildren m hm).hasSum)).summable
  unfold subtreeFlow
  calc
    (∑' n, if T.toRootedTree.Ancestor v n then f n else 0) =
        ∑' n, ((if n = v then f v else 0) +
          ∑ m ∈ T.children v, if T.toRootedTree.Ancestor m n then f n else 0) :=
      tsum_congr (descendant_indicator_split M T f v)
    _ = (∑' n, if n = v then f v else 0) +
        ∑' n, ∑ m ∈ T.children v, if T.toRootedTree.Ancestor m n then f n else 0 :=
      hsingle.tsum_add hchildsum
    _ = f v + ∑ m ∈ T.children v,
        ∑' n, if T.toRootedTree.Ancestor m n then f n else 0 := by
      rw [tsum_ite_eq, Summable.tsum_finsetSum hchildren]


variable [Countable J]

/-- Finite aggregate PV and clearing imply absolute summability of every
household's signed net-of-floor flow. -/
theorem netFlow_summable {μ : H → ℝ} {z : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) (h : H) :
    Summable (fun n => z.price n * (z.consumption h n - M.floor h (T.shock n))) := by
  have hsum := (hz.wealthIntegrand_norm_summable h T.root).of_norm
  change Summable (fun n => if T.toRootedTree.Ancestor T.root n then
    z.price n * (z.consumption h n - M.floor h (T.shock n)) else 0) at hsum
  simpa only [TreeProbability.root_ancestor, if_true] using hsum

/-- The defining infinite subtree wealth obeys one-step accounting. -/
theorem wealth_split {μ : H → ℝ} {z : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) (h : H) (v : J) :
    infiniteWealth M T h z.price (z.consumption h) v =
      z.price v * (z.consumption h v - M.floor h (T.shock v)) +
        ∑ m ∈ T.children v, infiniteWealth M T h z.price (z.consumption h) m :=
  subtreeFlow_split M T (netFlow_summable M T hz h) v

theorem slack_le_resources (s : S) : M.slack s ≤ M.resources s := by
  unfold Economy.slack Economy.resources Economy.endowment
  rw [Finset.sum_add_distrib]
  exact le_add_of_nonneg_left (Finset.sum_nonneg (fun h _ => (M.floor_pos h s).le))

theorem resources_sub_floor_sum (s : S) :
    M.resources s - ∑ h, M.floor h s = M.slack s := by
  unfold Economy.resources Economy.endowment Economy.slack
  rw [Finset.sum_add_distrib]
  ring

/-- Aggregate subtree wealth equals the discounted pledgeable-endowment
stream. This is an actual monetary present value, without normalization. -/
def dividendValue (p : J → ℝ) (v : J) : ℝ :=
  subtreeFlow M T (fun n => p n * M.slack (T.shock n)) v

theorem dividendFlow_summable {μ : H → ℝ} {z : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) :
    Summable (fun n => z.price n * M.slack (T.shock n)) := by
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (hz.price_pos n).le (M.pledgeable_sum_pos (T.shock n)).le)
    (fun n => mul_le_mul_of_nonneg_left (slack_le_resources M (T.shock n)) (hz.price_pos n).le)
    hz.finite_present_value

theorem sum_wealth_eq_dividendValue {μ : H → ℝ} {z : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) (v : J) :
    (∑ h, infiniteWealth M T h z.price (z.consumption h) v) = dividendValue M T z.price v := by
  unfold infiniteWealth dividendValue subtreeFlow
  have hs : ∀ h ∈ (Finset.univ : Finset H), Summable (fun n =>
      if T.toRootedTree.Ancestor v n then
        z.price n * (z.consumption h n - M.floor h (T.shock n)) else 0) :=
    fun h _ => (hz.wealthIntegrand_norm_summable h v).of_norm
  rw [← Summable.tsum_finsetSum hs]
  apply tsum_congr
  intro n
  by_cases ha : T.toRootedTree.Ancestor v n
  · simp only [if_pos ha]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hz.clearing]
    congr 1
    exact resources_sub_floor_sum M (T.shock n)
  · simp only [if_neg ha, Finset.sum_const_zero]

theorem dividendValue_nonneg {μ : H → ℝ} {z : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) (v : J) : 0 ≤ dividendValue M T z.price v := by
  rw [← sum_wealth_eq_dividendValue M T hz v]
  exact Finset.sum_nonneg (fun h _ => hz.wealth_nonneg h v)

theorem dividendValue_split {μ : H → ℝ} {z : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) (v : J) :
    dividendValue M T z.price v = z.price v * M.slack (T.shock v) +
      ∑ m ∈ T.children v, dividendValue M T z.price m :=
  subtreeFlow_split M T (dividendFlow_summable M T hz) v

theorem dividendValue_lower {μ : H → ℝ} {z : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) {δ : ℝ}
    (hδ : ∀ s, δ ≤ M.slack s) (v : J) :
    δ * z.price v ≤ dividendValue M T z.price v := by
  rw [dividendValue_split M T hz v]
  have hchild : 0 ≤ ∑ m ∈ T.children v, dividendValue M T z.price m :=
    Finset.sum_nonneg (fun m _ => dividendValue_nonneg M T hz m)
  have hmul := mul_le_mul_of_nonneg_left (hδ (T.shock v)) (hz.price_pos v).le
  nlinarith

/-- The aggregate dividend recursion plus a uniform normalized-value bound
yields a one-step contraction of total child dividend value. -/
theorem dividendValue_children_contraction {μ : H → ℝ} {z : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) {δ B : ℝ} (hδpos : 0 < δ) (hBpos : 0 < B)
    (hδ : ∀ s, δ ≤ M.slack s)
    (hupper : ∀ n, dividendValue M T z.price n ≤ B * z.price n) (v : J) :
    (∑ m ∈ T.children v, dividendValue M T z.price m) ≤
      (1 - δ / B) * dividendValue M T z.price v := by
  have hsplit := dividendValue_split M T hz v
  have hmul := mul_le_mul_of_nonneg_left (hδ (T.shock v)) (hz.price_pos v).le
  have hupper' := mul_le_mul_of_nonneg_left (hupper v) hδpos.le
  have hden : δ / B * dividendValue M T z.price v ≤ δ * z.price v := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hBpos).mpr
    nlinarith [hupper']
  nlinarith

/-- A one-step contraction iterates over the finite generations of the
actual event tree. -/
theorem generation_value_contraction (V : J → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ n, (∑ m ∈ T.children n, V m) ≤ ρ * V n)
    (origin : J) (k : ℕ) :
    (∑ n ∈ TreeProbability.generation M T origin k, V n) ≤ ρ ^ k * V origin := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [TreeProbability.generation_succ, Finset.sum_biUnion]
    · calc
        (∑ n ∈ TreeProbability.generation M T origin k, ∑ m ∈ T.children n, V m) ≤
            ∑ n ∈ TreeProbability.generation M T origin k, ρ * V n :=
          Finset.sum_le_sum (fun n _ => hstep n)
        _ = ρ * ∑ n ∈ TreeProbability.generation M T origin k, V n := by rw [Finset.mul_sum]
        _ ≤ ρ * (ρ ^ k * V origin) := mul_le_mul_of_nonneg_left ih hρ
        _ = ρ ^ (k + 1) * V origin := by rw [pow_succ]; ring
    · intro n _ m _ hnm
      exact TreeProbability.children_disjoint M T hnm

end MarkovEquilibrium.ContinuationAccounting
