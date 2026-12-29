import MarkovEquilibrium.Model

noncomputable section
open scoped BigOperators

namespace MarkovEquilibrium.TreeProbability
open Model
open Classical

variable {H S J : Type*} [Fintype H] [Fintype S]
variable (M : Economy H S) (T : EventTree M J)

theorem child_transition_pos {n m : J} (hm : m ∈ T.children n) :
    0 < M.transition (T.shock n) (T.shock m) := by
  have hp := T.probability_pos m
  rw [T.child_probability n m hm] at hp
  exact (mul_pos_iff_of_pos_left (T.probability_pos n)).mp hp

theorem shock_injective_on_children (n : J) :
    Set.InjOn T.shock (↑(T.children n) : Set J) := by
  intro m hm k hk hmk
  obtain ⟨v, _, huniq⟩ := T.successor n (T.shock m) (child_transition_pos M T hm)
  exact (huniq m ⟨hm, rfl⟩).trans (huniq k ⟨hk, hmk.symm⟩).symm

theorem children_probability_sum (n : J) :
    (∑ m ∈ T.children n, T.probability m) = T.probability n := by
  classical
  have hs : (∑ m ∈ T.children n, M.transition (T.shock n) (T.shock m)) = 1 := by
    rw [← Finset.sum_image (shock_injective_on_children M T n)]
    calc
      (∑ s ∈ (T.children n).image T.shock, M.transition (T.shock n) s) =
          ∑ s, M.transition (T.shock n) s := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro s _ hs
        apply le_antisymm _ (M.transition_nonneg _ _)
        by_contra hp
        have hpos : 0 < M.transition (T.shock n) s := lt_of_not_ge hp
        obtain ⟨m, hm, _⟩ := T.successor n s hpos
        exact hs (Finset.mem_image.mpr ⟨m, hm.1, hm.2⟩)
      _ = 1 := M.transition_sum _
  calc
    (∑ m ∈ T.children n, T.probability m) =
        ∑ m ∈ T.children n, T.probability n * M.transition (T.shock n) (T.shock m) := by
      apply Finset.sum_congr rfl
      intro m hm
      exact T.child_probability n m hm
    _ = T.probability n := by rw [← Finset.mul_sum, hs, mul_one]

theorem children_disjoint {n m : J} (hnm : n ≠ m) :
    Disjoint (T.children n) (T.children m) := by
  classical
  apply Finset.disjoint_left.mpr
  intro k hkn hkm
  exact hnm (((T.child_iff n k).mp hkn).2.symm.trans ((T.child_iff m k).mp hkm).2)

def generation (origin : J) (k : ℕ) : Finset J := by
  classical
  exact Nat.rec {origin} (fun _ s => s.biUnion T.children) k

@[simp] theorem generation_zero (origin : J) : generation M T origin 0 = {origin} := by
  classical
  rfl

theorem generation_succ (origin : J) (k : ℕ) :
    generation M T origin (k + 1) = (generation M T origin k).biUnion T.children := by
  classical
  rfl

theorem depth_parent (n : J) : T.depth (T.parent n) = T.depth n - 1 := by
  by_cases hn : n = T.root
  · subst n
    simp [T.parent_root, T.depth_root]
  · have h := T.depth_parent n hn
    omega

theorem depth_iterate (k : ℕ) (n : J) :
    T.depth ((T.parent^[k]) n) = T.depth n - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', depth_parent, ih]
    omega

theorem mem_generation_iff (origin n : J) (k : ℕ) :
    n ∈ generation M T origin k ↔
      T.depth n = T.depth origin + k ∧ (T.parent^[k]) n = origin := by
  classical
  induction k generalizing n with
  | zero => simp only [generation_zero, Finset.mem_singleton, Nat.add_zero, Function.iterate_zero, id_eq]; exact ⟨fun h => ⟨congrArg T.depth h, h⟩, fun h => h.2⟩
  | succ k ih =>
    rw [generation_succ, Finset.mem_biUnion]
    constructor
    · rintro ⟨m, hm, hn⟩
      have hm' := (ih m).mp hm
      have hn' := (T.child_iff m n).mp hn
      have hd := T.depth_parent n hn'.1
      rw [hn'.2] at hd
      refine ⟨by omega, ?_⟩
      rw [Function.iterate_succ_apply, hn'.2]
      exact hm'.2
    · rintro ⟨hd, hi⟩
      have hn : n ≠ T.root := by
        intro heq
        rw [heq, T.depth_root] at hd
        omega
      refine ⟨T.parent n, (ih _).mpr ?_, (T.child_iff _ n).mpr ⟨hn, rfl⟩⟩
      refine ⟨?_, ?_⟩
      · have hdp := T.depth_parent n hn
        omega
      · simpa only [Function.iterate_succ_apply] using hi

theorem ancestor_mem_generation {origin n : J} (h : T.toRootedTree.Ancestor origin n) :
    n ∈ generation M T origin (T.depth n - T.depth origin) := by
  obtain ⟨k, hk, heq⟩ := h
  have hd := depth_iterate M T k n
  rw [heq] at hd
  apply (mem_generation_iff M T origin n _).mpr
  have hdk : T.depth n - T.depth origin = k := by omega
  constructor
  · omega
  · simpa only [hdk] using heq

theorem generation_probability_sum (origin : J) (k : ℕ) :
    (∑ n ∈ generation M T origin k, T.probability n) = T.probability origin := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [generation_succ, Finset.sum_biUnion]
    · simp_rw [children_probability_sum M T]
      exact ih
    · intro n _ m _ hnm
      exact children_disjoint M T hnm

theorem generation_discount_sum (origin : J) (k : ℕ) :
    (∑ n ∈ generation M T origin k, discountProbability M T n) =
      discountProbability M T origin * M.beta ^ k := by
  classical
  calc
    (∑ n ∈ generation M T origin k, discountProbability M T n) =
        ∑ n ∈ generation M T origin k,
          M.beta ^ (T.depth origin + k) * T.probability n := by
      apply Finset.sum_congr rfl
      intro n hn
      simp only [discountProbability, ((mem_generation_iff M T origin n k).mp hn).1]
    _ = discountProbability M T origin * M.beta ^ k := by
      rw [← Finset.mul_sum, generation_probability_sum M T, pow_add]
      unfold discountProbability
      ring

theorem generations_disjoint (origin : J) {k l : ℕ} (hkl : k ≠ l) :
    Disjoint (generation M T origin k) (generation M T origin l) := by
  classical
  apply Finset.disjoint_left.mpr
  intro n hn hk
  have h1 := ((mem_generation_iff M T origin n k).mp hn).1
  have h2 := ((mem_generation_iff M T origin n l).mp hk).1
  omega

theorem discountProbability_pos (n : J) : 0 < discountProbability M T n := by
  exact mul_pos (pow_pos M.beta_pos _) (T.probability_pos n)

def conditionalDiscount (origin n : J) : ℝ := by
  classical
  exact if T.toRootedTree.Ancestor origin n then discountProbability M T n else 0

theorem finite_conditional_sum_le (origin : J) (u : Finset J) :
    (∑ n ∈ u, conditionalDiscount M T origin n) ≤
      discountProbability M T origin / (1 - M.beta) := by
  classical
  let v := u.filter (T.toRootedTree.Ancestor origin)
  let K := v.sup T.depth + 1
  let cover := (Finset.range K).biUnion (generation M T origin)
  have hv : v ⊆ cover := by
    intro n hn
    have hd := Finset.le_sup (s := v) (f := T.depth) hn
    have ha := (Finset.mem_filter.mp hn).2
    exact Finset.mem_biUnion.mpr
      ⟨T.depth n - T.depth origin, Finset.mem_range.mpr (by dsimp [K]; omega),
        ancestor_mem_generation M T ha⟩
  have hsum : (∑ n ∈ u, conditionalDiscount M T origin n) =
      ∑ n ∈ v, discountProbability M T n := by
    simp only [conditionalDiscount, v, Finset.sum_filter]
  rw [hsum]
  calc
    (∑ n ∈ v, discountProbability M T n) ≤ ∑ n ∈ cover, discountProbability M T n :=
      Finset.sum_le_sum_of_subset_of_nonneg hv (fun n _ _ => (discountProbability_pos M T n).le)
    _ = ∑ k ∈ Finset.range K, discountProbability M T origin * M.beta ^ k := by
      dsimp only [cover]
      rw [Finset.sum_biUnion]
      · simp_rw [generation_discount_sum M T]
      · intro k _ l _ hkl
        exact generations_disjoint M T origin hkl
    _ ≤ ∑' k : ℕ, discountProbability M T origin * M.beta ^ k := by
      apply Summable.sum_le_tsum
      · intro k _
        exact mul_nonneg (discountProbability_pos M T origin).le (pow_nonneg M.beta_pos.le _)
      · exact (summable_geometric_of_lt_one M.beta_pos.le M.beta_lt_one).mul_left _
    _ = discountProbability M T origin / (1 - M.beta) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one M.beta_pos.le M.beta_lt_one, div_eq_mul_inv]

theorem conditionalDiscount_summable (origin : J) :
    Summable (conditionalDiscount M T origin) := by
  apply summable_of_sum_le
    (c := discountProbability M T origin / (1 - M.beta))
  · intro n
    unfold conditionalDiscount
    split
    · exact (discountProbability_pos M T n).le
    · exact le_rfl
  · exact finite_conditional_sum_le M T origin

theorem conditionalDiscount_tsum_le (origin : J) :
    (∑' n, conditionalDiscount M T origin n) ≤
      discountProbability M T origin / (1 - M.beta) := by
  exact (conditionalDiscount_summable M T origin).tsum_le_of_sum_le
    (finite_conditional_sum_le M T origin)

theorem root_ancestor (n : J) : T.toRootedTree.Ancestor T.root n := by
  refine ⟨T.depth n, le_rfl, ?_⟩
  exact T.depth_eq_zero _ (by rw [depth_iterate]; omega)

@[simp] theorem conditionalDiscount_root (n : J) :
    conditionalDiscount M T T.root n = discountProbability M T n := by
  classical
  simp only [conditionalDiscount, if_pos (root_ancestor M T n)]

theorem discountProbability_summable : Summable (discountProbability M T) := by
  have heq : conditionalDiscount M T T.root = discountProbability M T :=
    funext (conditionalDiscount_root M T)
  rw [← heq]
  exact conditionalDiscount_summable M T T.root

theorem discountProbability_tsum_le :
    (∑' n, discountProbability M T n) ≤ 1 / (1 - M.beta) := by
  have h := conditionalDiscount_tsum_le M T T.root
  simpa only [conditionalDiscount_root, discountProbability, T.depth_root,
    pow_zero, T.probability_root, one_mul] using h

end MarkovEquilibrium.TreeProbability
