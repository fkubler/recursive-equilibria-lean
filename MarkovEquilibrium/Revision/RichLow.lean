import MarkovEquilibrium.Revision.Rich
import MarkovEquilibrium.Revision.RichOrder
import MarkovEquilibrium.Revision.Support

/-!
# Appendix C.7. Low discount factors

We argue by contradiction under finite support. This permits choosing a node
minimizing the largest consumption. At its first strict adjustment we enter
the region X. The order comparison then yields a shorter counting argument:
avoid one household forever and its consumption strictly falls on each change.
-/

noncomputable section
namespace MarkovEquilibrium.Revision.Rich
open Classical Model TreeProbability Continuation ContinuationAccounting PaperCE
  Regularity Restriction TreeIsomorphism PrimitiveBounds

variable {H J : Type*} [Fintype H] [Countable J] {M : Economy H H} {T : EventTree M J}
  {z : AllocationPrices H J} {D : Data M}

def alloc (z : AllocationPrices H J) (n : J) := fun i => z.consumption i n
def price (M : Economy H H) (T : EventTree M J) (z : AllocationPrices H J) (n : J) :=
  z.price n / discountProbability M T n
def uq (M : Economy H H) (T : EventTree M J) (z : AllocationPrices H J) (n : J) (i : H) :=
  nodeQ M T z n i / M.taste i i

structure Low (D : Data M) (T : EventTree M J) (z : AllocationPrices H J) : Prop where
  ce : CompetitiveEquilibrium M T z
  common : ∀ i j, M.gamma i = M.gamma j
  small : ∀ i, M.gamma i ≤ 1
  room : ((Fintype.card H : ℝ) - 1) * D.high + D.low < D.ω
  impatient : M.beta < D.threshold

namespace Low
variable (L : Low D T z)
include L

lemma cpos (n : J) (i : H) : 0 < alloc z n i :=
  ce_consumption_pos M T L.ce i n

omit [Countable J] in
lemma ppos (n : J) : 0 < price M T z n :=
  div_pos (L.ce.1 n) (discountProbability_pos M T n)

lemma upos (n : J) (i : H) : 0 < uq M T z n i :=
  div_pos (ce_nodeQ_pos_from_primitives M T L.ce i n) (M.taste_pos i i)

omit [Countable J] in
lemma marginal (n : J) (i : H) : price M T z n * uq M T z n i = (alloc z n i) ^ (-M.gamma i) := by
  unfold price uq nodeQ utilityWeight alloc
  rw [D.tastes i (T.shock n) i]
  change z.price n / discountProbability M T n *
    (discountProbability M T n * M.taste i i * (z.consumption i n) ^ (-M.gamma i) /
      z.price n / M.taste i i) = _
  field_simp [(L.ce.1 n).ne', (discountProbability_pos M T n).ne', (M.taste_pos i i).ne']
  ring

omit [Countable J] in
lemma sum (n : J) : (∑ i, alloc z n i) = D.ω := (L.ce.2.2.1 n).trans (D.resource _)

lemma comp {n m : J} {i j : H} :
    alloc z n i < alloc z m j ↔ price M T z m * uq M T z m j < price M T z n * uq M T z n i := by
  rw [L.marginal, L.marginal, L.common j i]
  exact (Real.rpow_lt_rpow_iff_of_neg (L.cpos m j) (L.cpos n i)
    (neg_neg_of_pos (M.gamma_pos i))).symm

lemma top_iff {n : J} {i j : H} : alloc z n i < alloc z n j ↔ uq M T z n j < uq M T z n i := by
  rw [L.comp, mul_lt_mul_left (L.ppos n)]

lemma eq_alloc_of_le {n m : J}
    (hle : ∀ i, price M T z n * uq M T z n i ≤ price M T z m * uq M T z m i) :
    alloc z n = alloc z m := by
  have hc (i : H) : alloc z m i ≤ alloc z n i :=
    le_of_not_gt (fun h => not_lt_of_ge (hle i) (L.comp.mp h))
  exact (funext fun i => (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun j _ => hc j).mp
    ((L.sum m).trans (L.sum n).symm) i (Finset.mem_univ i)).symm

lemma uq_le {n m : J} (hm : m ∈ T.children n) (i : H) :
    uq M T z m i ≤ uq M T z n i := by
  obtain ⟨hne, he⟩ := (T.child_iff n m).mp hm
  have h := ce_nodeQ_antitone_from_primitives M T L.ce i hne
  rw [he] at h
  exact div_le_div_of_nonneg_right h (M.taste_pos i i).le

lemma flat {n m : J} (he : uq M T z m = uq M T z n) :
    alloc z m = alloc z n ∧ price M T z m = price M T z n := by
  have hc : alloc z m = alloc z n := by
    rcases le_total (price M T z m) (price M T z n) with h | h
    · apply L.eq_alloc_of_le
      intro i
      rw [he]
      exact mul_le_mul_of_nonneg_right h (L.upos n i).le
    · symm
      apply L.eq_alloc_of_le
      intro i
      rw [he]
      exact mul_le_mul_of_nonneg_right h (L.upos n i).le
  refine ⟨hc, ?_⟩
  let i := T.shock n
  apply mul_right_cancel₀ (L.upos n i).ne'
  calc
    _ = price M T z m * uq M T z m i := by rw [he]
    _ = _ := by rw [L.marginal, L.marginal, hc]

lemma rises {n m : J} (hm : m ∈ T.children n) (he : uq M T z m ≠ uq M T z n) :
    price M T z n < price M T z m := by
  by_contra! h
  have hc := L.eq_alloc_of_le (n := m) (m := n)
    (fun i => mul_le_mul h (L.uq_le hm i) (L.upos m i).le (L.ppos n).le)
  apply he
  funext i
  refine le_antisymm (L.uq_le hm i) (le_of_not_gt ?_)
  intro hi
  have hlt := (mul_le_mul_of_nonneg_right h (L.upos m i).le).trans_lt
    (mul_lt_mul_of_pos_left hi (L.ppos n))
  rw [L.marginal, L.marginal, hc] at hlt
  exact lt_irrefl _ hlt

lemma drop_zero {n m : J} (hm : m ∈ T.children n) (i : H)
    (hi : uq M T z m i < uq M T z n i) :
    infiniteWealth M T i z.price (z.consumption i) m = 0 := by
  obtain ⟨hne, he⟩ := (T.child_iff n m).mp hm
  have h := ce_nodeQ_complementary_from_primitives M T L.ce i hne
  rw [he] at h
  have hq := (div_lt_div_iff_of_pos_right (M.taste_pos i i)).mp hi
  exact (mul_eq_zero.mp h).resolve_left (sub_pos.mpr hq).ne'

lemma drop_bound {n m : J} (hm : m ∈ T.children n) (i : H)
    (hi : uq M T z m i < uq M T z n i) : alloc z m i ≤ M.floor i (T.shock m) := by
  have hw := wealth_split M T (ce_innerConfiguration M T L.ce) i m
  rw [L.drop_zero hm i hi] at hw
  have hnn := Finset.sum_nonneg (s := T.children m) (fun j _ => ce_wealth_nonneg M T L.ce i j)
  apply sub_nonpos.mp
  apply (mul_le_mul_left (L.ce.1 m)).mp
  rw [mul_zero]
  change z.price m * (z.consumption i m - M.floor i (T.shock m)) ≤ 0
  linarith

lemma alloc_of_weights {n m : J} (he : nodeWeights M T z n = nodeWeights M T z m) :
    alloc z n = alloc z m := by
  let S := fun n => ∑ i, (nodeQ M T z n i)⁻¹
  letI : Nonempty H := ⟨T.shock n⟩
  have hs (j : J) : 0 < S j := Finset.sum_pos
    (fun i _ => inv_pos.mpr (ce_nodeQ_pos_from_primitives M T L.ce i j)) Finset.univ_nonempty
  have hw (i : H) : S n * uq M T z n i = S m * uq M T z m i := by
    have h : (nodeQ M T z n i)⁻¹ / S n = (nodeQ M T z m i)⁻¹ / S m := congrFun he i
    rw [← one_div, ← one_div, div_div, div_div, one_div, one_div, inv_inj] at h
    unfold uq
    rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (S n), mul_comm (S m), h]
  have he' (j : J) (i : H) :
      price M T z j * uq M T z j i = (price M T z j / S j) * (S j * uq M T z j i) := by
    field_simp [(hs j).ne']
    ring
  rcases le_total (price M T z n / S n) (price M T z m / S m) with h | h
  · apply L.eq_alloc_of_le
    intro i
    rw [he' n, he' m, hw i]
    exact mul_le_mul_of_nonneg_right h (mul_pos (hs m) (L.upos m i)).le
  · symm
    apply L.eq_alloc_of_le
    intro i
    rw [he' n, he' m, hw i]
    exact mul_le_mul_of_nonneg_right h (mul_pos (hs m) (L.upos m i)).le

lemma finite_alloc (hf : (Support M T z).Finite) : (Set.range (alloc z)).Finite := by
  let F := fun w : Support M T z => alloc z (Classical.choose w.property)
  letI := hf.fintype
  apply (Set.finite_range F).subset
  rintro _ ⟨n, rfl⟩
  let w : Support M T z := ⟨nodeWeights M T z n, n, rfl⟩
  exact ⟨w, L.alloc_of_weights (Classical.choose_spec w.property)⟩

end Low
end MarkovEquilibrium.Revision.Rich
