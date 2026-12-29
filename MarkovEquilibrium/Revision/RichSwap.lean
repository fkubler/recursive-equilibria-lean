import MarkovEquilibrium.Revision.RichLow

/-! Symmetry of admissible continuations, including heterogeneous constant
taste levels and the common scaling of incoming weights. -/

noncomputable section
namespace MarkovEquilibrium.Revision.Rich
open Classical Model TreeProbability Continuation ContinuationAccounting PaperCE
  Regularity Restriction TreeIsomorphism PrimitiveBounds

variable {H J K : Type*} [Fintype H] [Countable J] [Countable K]
  {M : Economy H H} {T : EventTree M J} {z : AllocationPrices H J} {D : Data M}

namespace Data
variable (D : Data M) (σ : H ≃ H)

include D in
lemma perm_transition (i j : H) : M.transition (σ i) (σ j) = M.transition i j := by
  by_cases h : i = j
  · subst j
    rw [D.diag, D.diag]
  · rw [D.change _ _ (σ.injective.ne h), D.change _ _ h]

def permTree (T : EventTree M J) : EventTree M J where
  toRootedTree := T.toRootedTree
  shock n := σ.symm (T.shock n)
  probability := T.probability
  probability_pos := T.probability_pos
  probability_root := T.probability_root
  children := T.children
  child_iff := T.child_iff
  child_probability := by
    intro n m hm
    rw [D.perm_transition σ.symm]
    exact T.child_probability n m hm
  successor := by
    intro n s hs
    have hh : 0 < M.transition (T.shock n) (σ s) := by
      simpa only [σ.apply_symm_apply] using hs.trans_eq
        (D.perm_transition σ (σ.symm (T.shock n)) s).symm
    obtain ⟨m, ⟨hm, he⟩, hu⟩ := T.successor n (σ s) hh
    exact ⟨m, ⟨hm, σ.symm_apply_eq.mpr he⟩, fun j hj => hu j ⟨hj.1, σ.symm_apply_eq.mp hj.2⟩⟩

end Data

def permute (σ : H ≃ H) (z : AllocationPrices H J) : AllocationPrices H J :=
  ⟨z.price, fun i => z.consumption (σ i)⟩

namespace Data
variable (D : Data M) (σ : H ≃ H)

omit [Countable J] in
lemma perm_wealth (T : EventTree M J) (z : AllocationPrices H J) (i : H) (n : J) :
    infiniteWealth M (D.permTree σ T) i (permute σ z).price ((permute σ z).consumption i) n =
      infiniteWealth M T (σ i) z.price (z.consumption (σ i)) n := by
  have hf (s : H) : M.floor i (σ.symm s) = M.floor (σ i) s := by
    rw [D.floors, D.floors, σ.eq_symm_apply]
  simp only [infiniteWealth, permTree, permute, hf]

omit [Countable J] in
lemma perm_q (hg : ∀ i j, M.gamma i = M.gamma j) (T : EventTree M J)
    (z : AllocationPrices H J) (i : H) (n : J) :
    nodeQ M (D.permTree σ T) (permute σ z) n i =
      M.taste i i / M.taste (σ i) (σ i) * nodeQ M T z n (σ i) := by
  simp only [nodeQ, utilityWeight, permTree, permute, discountProbability]
  rw [D.tastes i _ i, D.tastes (σ i) (T.shock n) (σ i), hg i (σ i)]
  rw [← mul_div_assoc]
  congr 1
  field_simp [(M.taste_pos (σ i) (σ i)).ne'] <;> ring

/-- The inherited multiplier can be set equal to the current one after
relabeling shocks and households, even when the initial floor had bound. -/
lemma perm_inner (hg : ∀ i j, M.gamma i = M.gamma j) {μ : H → ℝ}
    (ha : InnerConfiguration M T μ z) :
    InnerConfiguration M (D.permTree σ T) (nodeQ M (D.permTree σ T) (permute σ z) T.root)
      (permute σ z) := by
  have ht (i : H) : 0 < M.taste i i / M.taste (σ i) (σ i) :=
    div_pos (M.taste_pos _ _) (M.taste_pos _ _)
  refine ⟨?_, ha.price_pos, fun i n => ha.consumption_pos (σ i) n, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [D.perm_q σ hg]
    exact mul_pos (ht i) (inner_nodeQ_pos ha _ _)
  · intro n
    exact (σ.sum_comp (fun i => z.consumption i n)).trans
      ((ha.clearing n).trans ((D.resource _).trans (D.resource _).symm))
  · have hf := ha.finite_present_value
    simp only [D.resource] at hf ⊢
    exact hf
  · intro i n
    rw [D.perm_wealth]
    exact ha.wealth_nonneg _ _
  · intro i n
    by_cases he : n = T.root
    · subst n
      simp [incomingQ, permTree]
    rw [incomingQ, if_neg (show n ≠ (D.permTree σ T).root from he),
      D.perm_q σ hg, D.perm_q σ hg]
    exact mul_le_mul_of_nonneg_left (inner_nodeQ_antitone ha _ n he) (ht i).le
  · intro i n
    by_cases he : n = T.root
    · subst n
      simp [incomingQ, permTree]
    rw [incomingQ, if_neg (show n ≠ (D.permTree σ T).root from he),
      D.perm_q σ hg, D.perm_q σ hg, D.perm_wealth, ← mul_sub, mul_assoc]
    have hc := ha.complementarity (σ i) n
    rw [incomingQ, if_neg he] at hc
    exact (congrArg (fun x => M.taste i i / M.taste (σ i) (σ i) * x) hc).trans (mul_zero _)

end Data

namespace Low
variable (L : Low D T z)
include L

/-- Place a scaled continuation at a visited node onto any reference tree
with the appropriate initial shock, optionally permuting household names. -/
lemma placed (n : J) (σ : H ≃ H) {r : ℝ} (hr : 0 < r) (U : EventTree M K)
    (hs : U.shock U.root = σ.symm (T.shock n)) :
    ∃ w : AllocationPrices H K, InnerConfiguration M U (nodeQ M U w U.root) w ∧
      (∀ i, nodeQ M U w U.root i = M.taste i i * (r * uq M T z n (σ i))) ∧
      ∀ i, infiniteWealth M T (σ i) z.price (z.consumption (σ i)) n = 0 →
        infiniteWealth M U i w.price (w.consumption i) U.root = 0 := by
  let A := descendantTree M T n
  let B := D.permTree σ A
  let c := restrictedAllocation M T n r z
  let d := permute σ c
  let e : EventTreeIso M U B := eventTreeIso M U B hs
  let w := pullbackAllocation M U B e d
  have hx : InnerConfiguration M B (nodeQ M B d B.root) d :=
    D.perm_inner σ L.common (ce_subtree_innerConfiguration M T L.ce n hr)
  have hq : nodeQ M U w U.root = nodeQ M B d B.root := by
    funext i
    exact (pullback_nodeQ M U B e d U.root i).trans
      (congrArg (fun j => nodeQ M B d j i) e.root)
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [hq]
    exact pullback_innerConfiguration M U B e hx
  · intro i
    rw [hq]
    change nodeQ M (D.permTree σ A) (permute σ c) A.root i = _
    rw [D.perm_q σ L.common]
    have h := restricted_nodeQ M T L.ce.1 n hr A.root (σ i)
    change nodeQ M A c A.root (σ i) = r * nodeQ M T z n (σ i) at h
    rw [h, uq]
    ring
  · intro i hi
    dsimp only [w]
    rw [pullback_wealth M U B e, e.root]
    change infiniteWealth M (D.permTree σ A) i (permute σ c).price
      ((permute σ c).consumption i) A.root = 0
    rw [D.perm_wealth]
    exact (restricted_wealth M T n r z (σ i) A.root).trans
      (by change infiniteWealth M T (σ i) z.price (z.consumption (σ i)) n / _ = 0
          rw [hi, zero_div])

end Low
end MarkovEquilibrium.Revision.Rich
