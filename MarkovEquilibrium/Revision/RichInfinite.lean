import MarkovEquilibrium.Revision.RichEntry
import MarkovEquilibrium.Revision.RichSwap

/-! Theorem 7(a). A change in the identity of the rich household in X
forces it to become the new largest consumer. A household kept poor can
therefore visit arbitrarily many distinct consumption levels. -/

noncomputable section
namespace MarkovEquilibrium.Revision.Rich
open Classical Model TreeProbability Continuation ContinuationAccounting PaperCE
  Regularity Restriction TreeIsomorphism PrimitiveBounds

variable {H J : Type*} [Fintype H] [Countable J] {M : Economy H H} {T : EventTree M J}
  {z : AllocationPrices H J} {D : Data M}

namespace Low
variable (L : Low D T z)
include L

/-- Comparing a visited continuation with a relabeled, rescaled visited
continuation whose household σ j has zero wealth. -/
lemma comparison (n m : J) (σ : H ≃ H) (j : H) (r : ℝ) (hr : 0 < r)
    (hs : T.shock m = σ.symm (T.shock n))
    (hw : infiniteWealth M T (σ j) z.price (z.consumption (σ j)) n = 0)
    (hle : ∀ i, uq M T z m i ≤ r * uq M T z n (σ i))
    (he : uq M T z m j = r * uq M T z n (σ j)) :
    ∀ i, uq M T z m i = r * uq M T z n (σ i) := by
  let U := descendantTree M T m
  obtain ⟨a, ha, qa, wa⟩ := L.placed n σ hr U hs
  obtain ⟨b, hb, qb, _⟩ := L.placed m (Equiv.refl H) one_pos U rfl
  have qb' (i : H) : nodeQ M U b U.root i = M.taste i i * uq M T z m i := by
    simpa using qb i
  have hi (i : H) : nodeQ M U b U.root i ≤ nodeQ M U a U.root i := by
    rw [qa, qb']
    exact mul_le_mul_of_nonneg_left (hle i) (M.taste_pos _ _).le
  have heq : nodeQ M U b U.root j = nodeQ M U a U.root j := by rw [qa, qb', he]
  have hsame : nodeQ M U b U.root = nodeQ M U a U.root := by
    by_contra hne
    have hlt := RichOrder.wealth_strict ha hb L.small hi j heq hne rfl rfl
    rw [FiniteLimit.Cut.valAt, FiniteLimit.Cut.valAt, wa j hw, mul_zero] at hlt
    exact not_lt_of_ge (mul_nonneg (inner_nodeQ_pos hb j _).le (hb.wealth_nonneg _ _)) hlt
  intro i
  have hi' := congrFun hsame i
  rw [qa, qb'] at hi'
  exact mul_left_cancel₀ (M.taste_pos i i).ne' hi'

lemma overtakes {n m : J} (hn : InX D T z n) (hm : m ∈ T.children n)
    (hneq : T.shock m ≠ T.shock n) : uq M T z m (T.shock m) < uq M T z n (T.shock n) := by
  let i := T.shock n
  let j := T.shock m
  let σ := Equiv.swap i j
  have hij : uq M T z n i < uq M T z n j := L.top_iff.mp (hn.2.1 j hneq)
  by_contra! hh
  let r := uq M T z m j / uq M T z n i
  have hr : 1 ≤ r := (one_le_div (L.upos n i)).mpr hh
  have hi : uq M T z m i < r * uq M T z n (σ i) := by
    rw [show σ i = j from Equiv.swap_apply_left i j]
    exact ((L.uq_le hm i).trans_lt hij).trans_le (le_mul_of_one_le_left (L.upos n j).le hr)
  have hj : uq M T z m j = r * uq M T z n (σ j) := by
    rw [show σ j = i from Equiv.swap_apply_right i j]
    exact (div_mul_cancel₀ _ (L.upos n i).ne').symm
  have hle (k : H) : uq M T z m k ≤ r * uq M T z n (σ k) := by
    by_cases hki : k = i
    · subst k
      exact hi.le
    by_cases hkj : k = j
    · subst k
      exact hj.le
    rw [show σ k = k from Equiv.swap_apply_of_ne_of_ne hki hkj]
    exact (L.uq_le hm k).trans (le_mul_of_one_le_left (L.upos n k).le hr)
  have hs : T.shock m = σ.symm (T.shock n) := σ.eq_symm_apply.mpr (Equiv.swap_apply_right i j)
  have hw : infiniteWealth M T (σ j) z.price (z.consumption (σ j)) n = 0 := by
    rw [show σ j = i from Equiv.swap_apply_right i j]
    exact hn.2.2
  exact hi.ne (L.comparison n m σ j r (zero_lt_one.trans_le hr) hs hw hle hj i)

lemma next {n m : J} (hn : InX D T z n) (hm : m ∈ T.children n)
    (hneq : T.shock m ≠ T.shock n) :
    InX D T z m ∧ ∀ k, k ≠ T.shock m → alloc z m k < alloc z n k := by
  have hc := L.cap_next hm hn.1
  have ho := L.overtakes hn hm hneq
  have hd := ho.trans (L.top_iff.mp (hn.2.1 _ hneq))
  have he : uq M T z m ≠ uq M T z n := fun h => hd.ne (congrFun h _)
  refine ⟨⟨hc, ?_, L.drop_zero hm _ hd⟩, ?_⟩
  · intro k hk
    rw [L.top_iff, L.poor_fixed hm hc k hk]
    by_cases h : k = T.shock n
    · rw [h]
      exact ho
    exact ho.trans (L.top_iff.mp (hn.2.1 _ h))
  · intro k hk
    rw [L.comp, L.poor_fixed hm hc k hk]
    exact mul_lt_mul_of_pos_right (L.rises hm he) (L.upos n k)

omit L in
private lemma third (hH : 3 ≤ Fintype.card H) (i j : H) :
    ∃ k : H, k ≠ i ∧ k ≠ j := by
  by_contra! h
  have hu : (Finset.univ : Finset H) ⊆ {i, j} := by
    intro k _
    by_cases e : k = i
    · simp [e]
    simp [h k e]
  have hc := Finset.card_le_card hu
  have hb : ({i, j} : Finset H).card ≤ 2 := by
    simpa using Finset.card_insert_le i ({j} : Finset H)
  rw [Finset.card_univ] at hc
  omega

/-- A minimum among the visits to X with a fixed household poor would
be contradicted by a change to any third shock. -/
theorem infinite (hH : 3 ≤ Fintype.card H) : (Support M T z).Infinite := by
  intro hf
  obtain ⟨n, hn⟩ := L.entry hf
  obtain ⟨k, hk, _⟩ := third hH (T.shock n) (T.shock n)
  let S := {c : H → ℝ | ∃ u, InX D T z u ∧ k ≠ T.shock u ∧ alloc z u = c}
  have hs : S.Finite := (L.finite_alloc hf).subset (by
    rintro _ ⟨u, _, _, rfl⟩
    exact ⟨u, rfl⟩)
  obtain ⟨_, ⟨u, hu, _, rfl⟩, hmin⟩ := Set.exists_min_image S (fun c => c k) hs
    ⟨_, n, hn, hk, rfl⟩
  obtain ⟨j, hj, hjk⟩ := third hH (T.shock u) k
  obtain ⟨m, ⟨hm, hmj⟩, _⟩ := T.successor u j (by rw [D.change _ _ (Ne.symm hj)]; exact D.p_pos)
  have hm' : T.shock m ≠ T.shock u := hmj ▸ hj
  have hk' : k ≠ T.shock m := by rw [hmj]; exact Ne.symm hjk
  obtain ⟨hx, hlt⟩ := L.next hu hm hm'
  exact (not_lt_of_ge (hmin _ ⟨m, hx, hk', rfl⟩)) (hlt k hk')

end Low

/-- Theorem 7(a), with no restrictions on the initial shock or on the
division already present in M. -/
theorem theorem7a (D : Data M) (hH : 3 ≤ Fintype.card H)
    (hg : ∀ i j, M.gamma i = M.gamma j) (hs : ∀ i, M.gamma i ≤ 1)
    (hr : ((Fintype.card H : ℝ) - 1) * D.high + D.low < D.ω)
    (hb : M.beta < D.threshold) (hz : Equilibrium M T z) :
    (Support M T z).Infinite :=
  Low.infinite (D := D) ⟨(equilibrium_iff M T).mp hz, hg, hs, hr, hb⟩ hH

end MarkovEquilibrium.Revision.Rich
