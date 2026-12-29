import MarkovEquilibrium.FiniteEnergy
import MarkovEquilibrium.ContinuationAccounting
import MarkovEquilibrium.TreeProbability

/-! # The actual finite-horizon economy and its continuation boundary flows -/

noncomputable section
open scoped BigOperators
open Classical

namespace MarkovEquilibrium.FiniteTruncation
open Model TreeProbability Continuation ContinuationAccounting

variable {H S J : Type*} [Fintype H] [Fintype S]
variable (M : Economy H S) (T : EventTree M J)

def truncationSet (K : ℕ) : Finset J :=
  (Finset.range (K + 1)).biUnion (generation M T T.root)

theorem mem_truncationSet_iff (K : ℕ) (n : J) :
    n ∈ truncationSet M T K ↔ T.depth n ≤ K := by
  unfold truncationSet
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hn⟩
    have hdepth := ((mem_generation_iff M T T.root n k).mp hn).1
    rw [T.depth_root, zero_add] at hdepth
    have hk' := Finset.mem_range.mp hk
    omega
  · intro hn
    refine ⟨T.depth n, Finset.mem_range.mpr (by omega), ?_⟩
    simpa only [T.depth_root, Nat.sub_zero] using
      ancestor_mem_generation M T (root_ancestor M T n)

abbrev Node (K : ℕ) := {n : J // n ∈ truncationSet M T K}

def root (K : ℕ) : Node M T K :=
  ⟨T.root, (mem_truncationSet_iff M T K T.root).mpr (by rw [T.depth_root]; omega)⟩

def parent (K : ℕ) (n : Node M T K) : Node M T K :=
  ⟨T.parent n.val, (mem_truncationSet_iff M T K _).mpr
    ((Compatibility.depth_parent_le T.toRootedTree n.val).trans
      ((mem_truncationSet_iff M T K n.val).mp n.property))⟩

def tree (K : ℕ) : RootedTree (Node M T K) where
  root := root M T K
  parent := parent M T K
  depth := fun n => T.depth n.val
  parent_root := Subtype.ext T.parent_root
  depth_root := T.depth_root
  depth_eq_zero := fun n hn => Subtype.ext (T.depth_eq_zero n.val hn)
  depth_parent := fun n hn => T.depth_parent n.val (fun he => hn (Subtype.ext he))

@[simp] theorem tree_root_val (K : ℕ) : (tree M T K).root.val = T.root := rfl
@[simp] theorem tree_parent_val (K : ℕ) (n : Node M T K) :
    ((tree M T K).parent n).val = T.parent n.val := rfl
@[simp] theorem tree_depth (K : ℕ) (n : Node M T K) :
    (tree M T K).depth n = T.depth n.val := rfl

theorem iterate_parent_val (K k : ℕ) (n : Node M T K) :
    (((tree M T K).parent^[k]) n).val = (T.parent^[k]) n.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', tree_parent_val, ih]

theorem ancestor_iff (K : ℕ) (v n : Node M T K) :
    (tree M T K).Ancestor v n ↔ T.toRootedTree.Ancestor v.val n.val := by
  constructor
  · rintro ⟨k, hk, he⟩
    refine ⟨k, hk, ?_⟩
    have hv := congrArg Subtype.val he
    simpa only [iterate_parent_val] using hv
  · rintro ⟨k, hk, he⟩
    refine ⟨k, hk, Subtype.ext ?_⟩
    simpa only [iterate_parent_val] using he

include M T in
theorem households_nonempty : Nonempty H := by
  by_contra hn
  haveI : IsEmpty H := not_nonempty_iff.mp hn
  have hs := M.pledgeable_sum_pos (T.shock T.root)
  simpa using hs

def economy (μ : H → ℝ) (hμ : ∀ h, 0 < μ h) (K : ℕ) :
    FiniteEconomy H (Node M T K) where
  households_nonempty := households_nonempty M T
  tree := tree M T K
  gamma := M.gamma
  gamma_pos := M.gamma_pos
  a := fun h n => utilityWeight M T h n.val
  a_pos := fun h n => mul_pos (discountProbability_pos M T n.val) (M.taste_pos h _)
  floor := fun h n => M.floor h (T.shock n.val)
  floor_nonneg := fun h n => (M.floor_pos h (T.shock n.val)).le
  resources := fun n => M.resources (T.shock n.val)
  slack_pos := fun n => by
    rw [resources_sub_floor_sum]
    exact M.pledgeable_sum_pos _
  mu := μ
  mu_pos := hμ

def children (K : ℕ) (n : Node M T K) : Finset (Node M T K) :=
  Finset.univ.filter (fun m => m ≠ (tree M T K).root ∧ (tree M T K).parent m = n)

theorem mem_children_iff (K : ℕ) (n m : Node M T K) :
    m ∈ children M T K n ↔ m.val ∈ T.children n.val := by
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [T.child_iff]
  constructor
  · rintro ⟨hm, hp⟩
    exact ⟨fun he => hm (Subtype.ext he), congrArg Subtype.val hp⟩
  · rintro ⟨hm, hp⟩
    exact ⟨fun he => hm (congrArg Subtype.val he), Subtype.ext hp⟩

theorem children_sum (K : ℕ) (n : Node M T K) (f : J → ℝ) :
    (∑ m ∈ children M T K n, f m.val) =
      ∑ m ∈ T.children n.val, if m ∈ truncationSet M T K then f m else 0 := by
  let embed : Node M T K ↪ J := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (children M T K n).map embed =
      (T.children n.val).filter (fun m => m ∈ truncationSet M T K) := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(mem_children_iff M T K n k).mp hk, k.property⟩
    · rintro ⟨hm, hK⟩
      exact ⟨⟨m, hK⟩, (mem_children_iff M T K n ⟨m, hK⟩).mpr hm, rfl⟩
  change (∑ m ∈ children M T K n, f (embed m)) = _
  rw [← Finset.sum_map (children M T K n) embed f, he, Finset.sum_filter]

def omittedChildrenFlow (K : ℕ) (f : J → ℝ) (n : Node M T K) : ℝ :=
  ∑ m ∈ T.children n.val, if m ∈ truncationSet M T K then 0 else f m

theorem children_sum_add_omitted (K : ℕ) (f : J → ℝ) (n : Node M T K) :
    (∑ m ∈ children M T K n, f m.val) + omittedChildrenFlow M T K f n =
      ∑ m ∈ T.children n.val, f m := by
  rw [children_sum, omittedChildrenFlow, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  split_ifs <;> simp

theorem omittedChildrenFlow_nonneg (K : ℕ) (f : J → ℝ) (hf : ∀ n, 0 ≤ f n)
    (n : Node M T K) : 0 ≤ omittedChildrenFlow M T K f n := by
  unfold omittedChildrenFlow
  apply Finset.sum_nonneg
  intro m hm
  split_ifs
  · rfl
  · exact hf m

theorem omittedChildrenFlow_eq_zero (K : ℕ) (f : J → ℝ) (n : Node M T K)
    (hn : T.depth n.val < K) : omittedChildrenFlow M T K f n = 0 := by
  unfold omittedChildrenFlow
  apply Finset.sum_eq_zero
  intro m hm
  have hm' := (T.child_iff n.val m).mp hm
  have hd := T.depth_parent m hm'.1
  rw [hm'.2] at hd
  have hK : m ∈ truncationSet M T K := (mem_truncationSet_iff M T K m).mpr (by omega)
  exact if_pos hK

theorem sum_nodes (K : ℕ) (f : J → ℝ) :
    (∑ n : Node M T K, f n.val) = ∑ n ∈ truncationSet M T K, f n := by
  exact Finset.sum_coe_sort (truncationSet M T K) f

theorem finite_descendant_indicator_split (K : ℕ) (f : Node M T K → ℝ)
    (v n : Node M T K) :
    (if (tree M T K).Ancestor v n then f n else 0) =
      (if n = v then f n else 0) +
        ∑ m ∈ children M T K v, if (tree M T K).Ancestor m n then f n else 0 := by
  have he := descendant_indicator_split M T (fun _ => f n) v.val n.val
  have hc : (∑ m ∈ T.children v.val,
      if T.toRootedTree.Ancestor m n.val then f n else 0) =
      ∑ m ∈ children M T K v, if (tree M T K).Ancestor m n then f n else 0 := by
    simp_rw [ancestor_iff]
    rw [children_sum M T K v (fun m => if T.toRootedTree.Ancestor m n.val then f n else 0)]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hK : m ∈ truncationSet M T K
    · simp [hK]
    · have hanc : ¬T.toRootedTree.Ancestor m n.val := by
        intro ha
        have hd := Compatibility.ancestor_depth T.toRootedTree ha
        have hn := (mem_truncationSet_iff M T K n.val).mp n.property
        exact hK ((mem_truncationSet_iff M T K m).mpr (by omega))
      simp [hK, hanc]
  rw [hc] at he
  simpa only [ancestor_iff, Subtype.ext_iff] using he

theorem finite_subtreeFlow_split (K : ℕ) (f : Node M T K → ℝ) (v : Node M T K) :
    (∑ n, if (tree M T K).Ancestor v n then f n else 0) =
      f v + ∑ m ∈ children M T K v,
        ∑ n, if (tree M T K).Ancestor m n then f n else 0 := by
  calc
    _ = ∑ n, ((if n = v then f n else 0) +
        ∑ m ∈ children M T K v, if (tree M T K).Ancestor m n then f n else 0) :=
      Finset.sum_congr rfl (fun n _ => finite_descendant_indicator_split M T K f v n)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp

theorem finiteWealth_accounting (μ : H → ℝ) (hμ : ∀ h, 0 < μ h) (K : ℕ)
    (h : H) (p c : Node M T K → ℝ) (v : Node M T K) :
    finiteWealth (economy M T μ hμ K) h p c v =
      p v * (c v - M.floor h (T.shock v.val)) +
        ∑ m ∈ children M T K v, finiteWealth (economy M T μ hμ K) h p c m := by
  exact finite_subtreeFlow_split M T K
    (fun n => p n * (c n - M.floor h (T.shock n.val))) v

theorem finiteWealth_root (μ : H → ℝ) (hμ : ∀ h, 0 < μ h) (K : ℕ)
    (h : H) (p c : Node M T K → ℝ) :
    finiteWealth (economy M T μ hμ K) h p c (root M T K) =
      ∑ n, p n * (c n - M.floor h (T.shock n.val)) := by
  unfold finiteWealth
  apply Finset.sum_congr rfl
  intro n hn
  have ha : (tree M T K).Ancestor (root M T K) n :=
    (ancestor_iff M T K _ n).mpr (root_ancestor M T n.val)
  exact if_pos ha

variable [Countable J]

/-- The actual infinite continuation, restricted to the finite tree, has a
nonnegative boundary inflow at each terminal node. -/
theorem restricted_wealth_accounting {μ : H → ℝ} {z : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) (K : ℕ) (h : H) (n : Node M T K) :
    infiniteWealth M T h z.price (z.consumption h) n.val =
      z.price n.val * (z.consumption h n.val - M.floor h (T.shock n.val)) +
      (∑ m ∈ children M T K n,
        infiniteWealth M T h z.price (z.consumption h) m.val) +
      omittedChildrenFlow M T K
        (infiniteWealth M T h z.price (z.consumption h)) n := by
  rw [wealth_split M T hz h n.val]
  rw [add_assoc, children_sum_add_omitted]

theorem restricted_terminal_inflow_nonneg {μ : H → ℝ} {z : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) (K : ℕ) (h : H) (n : Node M T K) :
    0 ≤ omittedChildrenFlow M T K
      (infiniteWealth M T h z.price (z.consumption h)) n :=
  omittedChildrenFlow_nonneg M T K _ (hz.wealth_nonneg h) n

/-- Root-wealth comparison gives the required approximation estimate directly
from a signed present-value decomposition. -/
theorem expenditure_error_le_tail {μ : H → ℝ} {z : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) (K : ℕ) (h : H) (cT : Node M T K → ℝ)
    (hroot : finiteWealth (economy M T μ hz.mu_pos K) h
      (fun n => z.price n.val) cT (root M T K) ≤
      infiniteWealth M T h z.price (z.consumption h) T.root) :
    (∑ n : Node M T K, z.price n.val * (cT n - z.consumption h n.val)) ≤
      ∑' n : {n // n ∉ truncationSet M T K}, z.price n.val * M.resources (T.shock n.val) := by
  let d : J → ℝ := fun n => z.price n * (z.consumption h n - M.floor h (T.shock n))
  have hd : Summable d := netFlow_summable M T hz h
  have heq := hd.sum_add_tsum_subtype_compl (truncationSet M T K)
  have hw : infiniteWealth M T h z.price (z.consumption h) T.root = ∑' n, d n := by
    unfold infiniteWealth
    simp only [root_ancestor M T, if_true]
    rfl
  rw [finiteWealth_root, hw, ← heq, ← sum_nodes] at hroot
  have hdiff : (∑ n : Node M T K, z.price n.val * (cT n - z.consumption h n.val)) =
      (∑ n : Node M T K, z.price n.val * (cT n - M.floor h (T.shock n.val))) -
        ∑ n : Node M T K, d n.val := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp [d]
    ring
  rw [hdiff]
  apply (show _ ≤ ∑' n : {n // n ∉ truncationSet M T K}, d n.val by linarith).trans
  apply Summable.tsum_le_tsum _ (hd.subtype _) (hz.finite_present_value.subtype _)
  intro n
  dsimp [d]
  apply mul_le_mul_of_nonneg_left _ (hz.price_pos n.val).le
  have hc := hz.consumption_le_resources h n.val
  linarith [M.floor_pos h (T.shock n.val)]

end MarkovEquilibrium.FiniteTruncation
