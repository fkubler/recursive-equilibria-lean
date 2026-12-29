import MarkovEquilibrium.ContinuationAccounting

/-!
# Uniform present-value tails from the dividend recursion

Finite node cutoffs and total generation masses are used throughout, so the
argument does not confuse a pointwise geometric bound with summability on a
branching tree.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace MarkovEquilibrium.ContinuationTails
open Model Continuation ContinuationAccounting Classical

variable {H S J : Type*} [Fintype H] [Fintype S]
variable (M : Economy H S) (T : EventTree M J)

/-- All nodes before depth `K`; this set is finite by the event-tree
primitives. -/
def levelCutoff (K : ℕ) : Finset J :=
  (Finset.range K).biUnion (TreeProbability.generation M T T.root)

theorem mem_root_generation (n : J) :
    n ∈ TreeProbability.generation M T T.root (T.depth n) := by
  have h := TreeProbability.ancestor_mem_generation M T (TreeProbability.root_ancestor M T n)
  simpa only [T.depth_root, Nat.sub_zero] using h

@[simp] theorem mem_levelCutoff (K : ℕ) (n : J) :
    n ∈ levelCutoff M T K ↔ T.depth n < K := by
  unfold levelCutoff
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hn⟩
    have hd := ((TreeProbability.mem_generation_iff M T T.root n k).mp hn).1
    rw [T.depth_root, Nat.zero_add] at hd
    exact hd ▸ Finset.mem_range.mp hk
  · intro hn
    exact ⟨T.depth n, Finset.mem_range.mpr hn, mem_root_generation M T n⟩

/-- A bound on *total generation mass* implies a bound on all subsequent
mass. This is the finite-cover proof of the geometric PV-tail estimate. -/
theorem generation_mass_tail {f : J → ℝ} (hf : Summable f)
    (hf0 : ∀ n, 0 ≤ f n) {A ρ : ℝ} (hA : 0 ≤ A) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hgen : ∀ k, (∑ n ∈ TreeProbability.generation M T T.root k, f n) ≤ A * ρ ^ k)
    (K : ℕ) :
    (∑' n : {n // n ∉ levelCutoff M T K}, f n) ≤ A * ρ ^ K / (1 - ρ) := by
  apply (hf.subtype _).tsum_le_of_sum_le
  intro u
  let v : Finset J := u.image Subtype.val
  let L : ℕ := v.sup T.depth + 1
  let cover : Finset J :=
    (Finset.range L).biUnion (fun j => TreeProbability.generation M T T.root (K + j))
  have hu : (∑ n ∈ u, f n) = ∑ n ∈ v, f n := by
    dsimp [v]
    rw [Finset.sum_image]
    intro n _ m _ hnm
    exact Subtype.ext hnm
  have hv : v ⊆ cover := by
    intro n hn
    obtain ⟨m, hm, hmn⟩ := Finset.mem_image.mp hn
    have hdepthK : K ≤ T.depth n := by
      have hnot := m.property
      change (m : J) ∉ levelCutoff M T K at hnot
      rw [mem_levelCutoff] at hnot
      have heq : (m : J) = n := hmn
      rw [heq] at hnot
      omega
    have hdepthL := Finset.le_sup (s := v) (f := T.depth) hn
    apply Finset.mem_biUnion.mpr
    refine ⟨T.depth n - K, Finset.mem_range.mpr (by dsimp [L]; omega), ?_⟩
    have heq : K + (T.depth n - K) = T.depth n := by omega
    rw [heq]
    exact mem_root_generation M T n
  have hgeom : Summable (fun j : ℕ => A * ρ ^ (K + j)) := by
    have h := (summable_geometric_of_lt_one hρ0 hρ1).mul_left (A * ρ ^ K)
    simpa only [pow_add, mul_assoc] using h
  dsimp only [Function.comp_def]
  rw [hu]
  calc
    (∑ n ∈ v, f n) ≤ ∑ n ∈ cover, f n :=
      Finset.sum_le_sum_of_subset_of_nonneg hv (fun n _ _ => hf0 n)
    _ = ∑ j ∈ Finset.range L,
        ∑ n ∈ TreeProbability.generation M T T.root (K + j), f n := by
      dsimp only [cover]
      rw [Finset.sum_biUnion]
      intro i _ j _ hij
      exact TreeProbability.generations_disjoint M T T.root (by omega)
    _ ≤ ∑ j ∈ Finset.range L, A * ρ ^ (K + j) :=
      Finset.sum_le_sum (fun j _ => hgen (K + j))
    _ ≤ ∑' j : ℕ, A * ρ ^ (K + j) :=
      Summable.sum_le_tsum _ (fun j _ => mul_nonneg hA (pow_nonneg hρ0 _)) hgeom
    _ = A * ρ ^ K / (1 - ρ) := by
      simp_rw [pow_add, ← mul_assoc]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]

variable [Countable J]

theorem dividend_contraction_ratio {μ : H → ℝ} {z : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) {δ B : ℝ} (hδpos : 0 < δ) (hBpos : 0 < B)
    (hδ : ∀ s, δ ≤ M.slack s)
    (hupper : ∀ n, dividendValue M T z.price n ≤ B * z.price n) :
    0 ≤ 1 - δ / B ∧ 1 - δ / B < 1 := by
  have hδB : δ ≤ B :=
    (mul_le_mul_right (hz.price_pos T.root)).mp
      ((dividendValue_lower M T hz hδ T.root).trans (hupper T.root))
  exact ⟨sub_nonneg.mpr ((div_le_one hBpos).mpr hδB),
    sub_lt_self _ (div_pos hδpos hBpos)⟩

theorem generation_price_bound {μ : H → ℝ} {z : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) {δ B : ℝ} (hδpos : 0 < δ) (hBpos : 0 < B)
    (hδ : ∀ s, δ ≤ M.slack s)
    (hupper : ∀ n, dividendValue M T z.price n ≤ B * z.price n)
    (origin : J) (k : ℕ) :
    (∑ n ∈ TreeProbability.generation M T origin k, z.price n) ≤
      (1 - δ / B) ^ k * dividendValue M T z.price origin / δ := by
  have hρ := (dividend_contraction_ratio M T hz hδpos hBpos hδ hupper).1
  have hV := generation_value_contraction M T (dividendValue M T z.price) hρ
    (dividendValue_children_contraction M T hz hδpos hBpos hδ hupper) origin k
  apply (le_div_iff₀ hδpos).mpr
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum (fun n _ => ?_)).trans hV
  simpa only [mul_comm] using dividendValue_lower M T hz hδ n

end MarkovEquilibrium.ContinuationTails
