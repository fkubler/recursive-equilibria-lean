import MarkovEquilibrium.Revision.RichLow

/-! Theorem 7(a), the first entry into X under a hypothetical finite support. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Rich
open Classical Model TreeProbability Continuation ContinuationAccounting PaperCE
  Regularity Restriction TreeIsomorphism PrimitiveBounds

variable {H J : Type*} [Fintype H] [Countable J] {M : Economy H H} {T : EventTree M J}
  {z : AllocationPrices H J} {D : Data M}

def InX (D : Data M) (T : EventTree M J) (z : AllocationPrices H J) (n : J) : Prop :=
  (∀ i, alloc z n i ≤ D.high) ∧ (∀ i, i ≠ T.shock n → alloc z n i < alloc z n (T.shock n)) ∧
  infiniteWealth M T (T.shock n) z.price (z.consumption (T.shock n)) n = 0

namespace Low
variable (L : Low D T z)
include L

/-- If weights were unchanged below a node, a household consuming at most
ω/H would have negative wealth in its own rich state. We use the Bellman
solution shifted to have minimum wealth zero. -/
lemma no_flat (n : J) (hf : ∀ j, T.toRootedTree.Ancestor n j → uq M T z j = uq M T z n) :
    False := by
  letI : Nonempty H := ⟨T.shock n⟩
  obtain ⟨i, hi⟩ : ∃ i, alloc z n i ≤ D.x := by
    by_contra! h
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
    rw [L.sum n, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D.x_eq] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨v, hv, hvi⟩ : ∃ v, T.toRootedTree.Ancestor n v ∧ T.shock v = i := by
    by_cases hs : T.shock n = i
    · exact ⟨n, Compatibility.ancestor_self _ _, hs⟩
    obtain ⟨v, ⟨hv, hvi⟩, _⟩ := T.successor n i (by rw [D.change _ _ hs]; exact D.p_pos)
    exact ⟨v, ancestor_of_child_ancestor M T hv (Compatibility.ancestor_self _ _), hvi⟩
  let y := D.x - (1 - M.beta) * D.base
  let g := fun s => y - M.floor i s
  let V := fun s => D.value i s - D.base
  have hy : alloc z n i < y := hi.trans_lt (lt_sub_iff_add_lt.mpr
    (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (sub_pos.mpr M.beta_lt_one)
      (lt_of_not_ge (fun h => not_le_of_gt L.impatient (D.base_nonneg_iff.mp h))))))
  have hv0 (s : H) : 0 ≤ V s := by
    have hsp : 0 < D.spread := div_pos (sub_pos.mpr D.gap) D.denom_pos
    dsimp only [V, Data.value]
    split_ifs <;> linarith
  have he (s : H) : V s = g s + M.beta * ∑ t, M.transition s t * V t := by
    dsimp only [V, g, y]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, M.transition_sum, one_mul]
    linarith only [D.bellman i s]
  have h0 := discounted_value M T V g hv0 he v
  have hvz : V (T.shock v) = 0 := by
    simp [V, Data.value, hvi]
  rw [hvz, mul_zero] at h0
  let f := fun j => discountProbability M T j * g (T.shock j)
  let a := fun j => z.price j * (alloc z j i - M.floor i (T.shock j))
  let b := fun j => price M T z n * f j
  have hw : 0 ≤ subtreeFlow M T a v := ce_wealth_nonneg M T L.ce i v
  have hb : subtreeFlow M T b v = 0 := by
    have hb' : subtreeFlow M T b v = price M T z n * subtreeFlow M T f v := by
      unfold subtreeFlow
      rw [← tsum_mul_left]
      apply tsum_congr
      intro j
      dsimp only [b]
      split_ifs <;> simp
    rw [hb', show subtreeFlow M T f v = 0 from h0, mul_zero]
  have hlt (j : J) (hj : T.toRootedTree.Ancestor v j) : a j < b j := by
    obtain ⟨hc, hp⟩ := L.flat (hf j (ancestor_trans M T hv hj))
    have hp' : price M T z n * discountProbability M T j = z.price j :=
      (div_eq_iff (discountProbability_pos M T j).ne').mp hp |>.symm
    dsimp only [a, b, f, g]
    rw [← mul_assoc, hp', hc]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hy _) (L.ce.1 j)
  have sa : Summable a := inner_surplus_summable (ce_innerConfiguration M T L.ce) i
  have sb : Summable b := (summable_discount_shock M T (discountProbability_summable M T) g).mul_left _
  have hlt' : subtreeFlow M T a v < subtreeFlow M T b v := by
    apply (subtreeFlow_summable M T sa v).tsum_lt_tsum _ (i := v) _ (subtreeFlow_summable M T sb v)
    · intro j
      dsimp only
      split_ifs with h
      · exact (hlt j h).le
      exact le_rfl
    · simpa only [if_pos (Compatibility.ancestor_self T.toRootedTree v)] using
        hlt v (Compatibility.ancestor_self _ _)
  exact not_le_of_gt hlt' (hb.trans_le hw)

/-- From each node, a first adjustment is reachable. -/
lemma change_exists (n : J) :
    ∃ k m, uq M T z k = uq M T z n ∧ m ∈ T.children k ∧ uq M T z m ≠ uq M T z k := by
  by_contra! h
  apply L.no_flat n
  intro j hj
  have g (d : ℕ) : ∀ u, T.depth u ≤ d → T.toRootedTree.Ancestor n u →
      uq M T z u = uq M T z n := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro u hu ha
      by_cases he : u = n
      · rw [he]
      let w : Descendant M T n := ⟨u, ha⟩
      have hne : u ≠ T.root := descendant_ne_root M T w he
      have hd := T.depth_parent u hne
      have hp := ih (T.depth (T.parent u)) (by omega) _ le_rfl (descendant_parent M T w he)
      exact (h (T.parent u) u hp ((T.child_iff _ _).mpr ⟨hne, rfl⟩)).trans hp
  exact g _ j le_rfl hj

/-- The cap on consumption persists even when the shock changes. -/
lemma cap_next {k m : J} (hm : m ∈ T.children k) (hc : ∀ i, alloc z k i ≤ D.high) :
    ∀ i, alloc z m i ≤ D.high := by
  intro i
  rcases (L.uq_le hm i).eq_or_lt with he | hl
  · by_cases h : uq M T z m = uq M T z k
    · rw [(L.flat h).1]
      exact hc i
    refine le_trans (b := alloc z k i) (le_of_lt ?_) (hc i)
    rw [L.comp, he]
    exact mul_lt_mul_of_pos_right (L.rises hm h) (L.upos k i)
  · apply (L.drop_bound hm i hl).trans
    rw [D.floors]
    split_ifs <;> linarith [D.gap]

omit [Countable J] in
/-- Under the cap, a poor household has strictly positive spot surplus. -/
lemma above_low (m : J) (hc : ∀ i, alloc z m i ≤ D.high) (j : H) : D.low < alloc z m j := by
  by_contra! hj
  have hle (i : H) : alloc z m i ≤ D.high + (if i = j then D.low - D.high else 0) := by
    by_cases h : i = j
    · subst i
      simp [hj]
    · simpa [h] using hc i
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
  simp only [L.sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
  linarith only [hs, L.room]

lemma poor_fixed {k m : J} (hm : m ∈ T.children k) (hc : ∀ i, alloc z m i ≤ D.high)
    (i : H) (hi : i ≠ T.shock m) : uq M T z m i = uq M T z k i := by
  refine le_antisymm (L.uq_le hm i) (le_of_not_gt ?_)
  intro hlt
  have h := L.drop_bound hm i hlt
  rw [D.floors, if_neg hi, add_zero] at h
  exact not_le_of_gt (L.above_low m hc i) h

/-- A minimal largest consumption exists under finite support. After a
change, all nonadjusting consumers consume strictly less than this minimum
of maxima. Thus a new largest consumer must have adjusted. -/
theorem entry (hf : (Support M T z).Finite) : ∃ m, InX D T z m := by
  letI : Nonempty H := ⟨T.shock T.root⟩
  choose top _ ht using fun c : H → ℝ => Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := Set.exists_min_image _ (fun c => c (top c))
    (L.finite_alloc hf) ⟨_, T.root, rfl⟩
  obtain ⟨k, m, hk, hm, hne⟩ := L.change_exists n
  have hkn := (L.flat hk).1
  let j := top (alloc z m)
  have hj : ∀ i, alloc z m i ≤ alloc z m j := fun i => ht _ _ (Finset.mem_univ i)
  have hfix (i : H) (he : uq M T z m i = uq M T z k i) : alloc z m i < alloc z m j := by
    have hlt : alloc z m i < alloc z k i := by
      rw [L.comp, he]
      exact mul_lt_mul_of_pos_right (L.rises hm hne) (L.upos k i)
    rw [hkn] at hlt
    exact hlt.trans_le ((ht _ i (Finset.mem_univ i)).trans (hmin _ ⟨m, rfl⟩))
  have hd : uq M T z m j < uq M T z k j :=
    (L.uq_le hm j).lt_of_ne (fun he => (lt_irrefl _) (hfix j he))
  have hc (i : H) : alloc z m i ≤ D.high := by
    apply (hj i).trans
    apply (L.drop_bound hm j hd).trans
    rw [D.floors]
    split_ifs <;> linarith [D.gap]
  have he : j = T.shock m := by
    by_contra hj'
    exact hd.ne (L.poor_fixed hm hc j hj')
  refine ⟨m, hc, ?_, ?_⟩
  · intro i hi
    rw [← he]
    exact hfix i (L.poor_fixed hm hc i hi)
  · rw [← he]
    exact L.drop_zero hm j hd

end Low
end MarkovEquilibrium.Revision.Rich
