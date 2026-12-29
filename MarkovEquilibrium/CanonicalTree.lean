import MarkovEquilibrium.Paper

/-! A canonical positive-probability event tree from any initial shock,
including Markov chains with zero transitions. The resulting stationary
policy no longer takes an auxiliary family of reference trees as input. -/
noncomputable section
namespace MarkovEquilibrium
open Classical Model TreeProbability
variable {H S J K : Type*} [Fintype H] [Fintype S] (M : Economy H S)

namespace CanonicalTree
variable (s : S)

/-- Lists store shocks after the root in reverse chronology. -/
def mass : List S → ℝ
  | [] => 1
  | t :: l => mass l * M.transition (l.headD s) t

lemma mass_nonneg (l : List S) : 0 ≤ mass M s l := by
  induction l with
  | nil => exact zero_le_one
  | cons t l h => exact mul_nonneg h (M.transition_nonneg _ _)

abbrev History := {l : List S // 0 < mass M s l}
def root : History M s := ⟨[],one_pos⟩
def shock (n : History M s) := n.val.headD s

lemma step_pos (t : S) (l : List S) (h : 0 < mass M s (t::l)) :
    0 < mass M s l ∧ 0 < M.transition (l.headD s) t := by
  rw [mass] at h
  exact (mul_pos_iff.mp h).resolve_right fun h' => not_lt_of_ge (mass_nonneg M s l) h'.1

def parent (n : History M s) : History M s :=
  ⟨n.val.tail,by
    rcases n with ⟨_|⟨t,l⟩,hn⟩
    · exact one_pos
    · exact (step_pos M s t l hn).1⟩

abbrev Next (n : History M s) := {t : S // 0 < M.transition (shock M s n) t}

def child (n : History M s) (t : Next M s n) : History M s :=
  ⟨t.val :: n.val,mul_pos n.property t.property⟩

def children (n : History M s) := Finset.univ.image (child M s n)

lemma children_iff (n m : History M s) :
    m ∈ children M s n ↔ m.val = shock M s m :: n.val := by
  rw [children,Finset.mem_image]
  constructor
  · rintro ⟨t,_,rfl⟩
    rfl
  · intro he
    have hm := m.property
    rw [he] at hm
    exact ⟨⟨shock M s m,(step_pos M s _ _ hm).2⟩,Finset.mem_univ _,Subtype.ext he.symm⟩

lemma children_parent (n m : History M s) :
    m ∈ children M s n ↔ m ≠ root M s ∧ parent M s m = n := by
  rw [children_iff]
  constructor
  · intro h
    constructor
    · intro he
      rw [he] at h
      exact List.noConfusion h
    · apply Subtype.ext
      change m.val.tail = n.val
      rw [h,List.tail_cons]
  · rintro ⟨h, rfl⟩
    rcases m with ⟨_|⟨t,l⟩,hm⟩
    · exact (h rfl).elim
    · rfl

def histories : EventTree M (History M s) where
  root := root M s
  parent := parent M s
  depth := fun n => n.val.length
  parent_root := rfl
  depth_root := rfl
  depth_eq_zero := fun n h => Subtype.ext (List.length_eq_zero_iff.mp h)
  depth_parent := by
    rintro ⟨_|⟨t,l⟩,hn⟩ h
    · exact (h rfl).elim
    · rfl
  shock := shock M s
  probability := fun n => mass M s n.val
  probability_pos := fun n => n.property
  probability_root := rfl
  children := children M s
  child_iff := children_parent M s
  child_probability := by
    intro n m h
    rw [(children_iff M s n m).mp h,mass]
    rfl
  successor := by
    intro n t ht
    refine ⟨child M s n ⟨t,ht⟩,⟨(children_iff M s n _).mpr rfl,rfl⟩,?_⟩
    rintro k ⟨hk,he⟩
    apply Subtype.ext
    rw [(children_iff M s n k).mp hk,he]
    rfl

/-- No event tree with stochastic rows has a terminal date. -/
theorem infinite (T : EventTree M J) : Infinite J := by
  apply Infinite.of_surjective T.depth
  intro k
  obtain ⟨n,hn⟩ : (generation M T T.root k).Nonempty := by
    by_contra h
    have he := generation_probability_sum M T T.root k
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty,T.probability_root] at he
    exact zero_ne_one he
  exact ⟨n,by simpa only [T.depth_root, zero_add] using
    ((mem_generation_iff M T T.root n k).mp hn).1⟩

/-- Transport a tree to a different set of node labels. -/
def relabel (T : EventTree M J) (e : J ≃ K) : EventTree M K where
  root := e T.root
  parent := fun n => e (T.parent (e.symm n))
  depth := fun n => T.depth (e.symm n)
  parent_root := by simp [T.parent_root]
  depth_root := by simp [T.depth_root]
  depth_eq_zero := by
    intro n h
    exact e.symm_apply_eq.mp (T.depth_eq_zero _ h)
  depth_parent := by
    intro n h
    rw [e.symm_apply_apply]
    exact T.depth_parent _ (fun he => h (e.symm_apply_eq.mp he))
  shock := fun n => T.shock (e.symm n)
  probability := fun n => T.probability (e.symm n)
  probability_pos := fun _ => T.probability_pos _
  probability_root := by simp [T.probability_root]
  children := fun n => (T.children (e.symm n)).map e.toEmbedding
  child_iff := by
    intro n m
    have iff : m ∈ (T.children (e.symm n)).map e.toEmbedding ↔
        e.symm m ∈ T.children (e.symm n) := by
      rw [Finset.mem_map]
      constructor
      · rintro ⟨v,hv,rfl⟩
        simpa using hv
      · intro h
        exact ⟨_,h,e.apply_symm_apply m⟩
    rw [iff,T.child_iff]
    simp only [ne_eq,e.symm_apply_eq,e.apply_eq_iff_eq_symm_apply]
  child_probability := by
    intro n m h
    apply T.child_probability
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp h
    simpa using hv
  successor := by
    intro n t ht
    obtain ⟨v,⟨hv,hvt⟩,uniq⟩ := T.successor (e.symm n) t ht
    refine ⟨e v,⟨Finset.mem_map.mpr ⟨v,hv,rfl⟩,by simpa using hvt⟩,?_⟩
    rintro w ⟨hw,hwt⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hw
    exact congrArg e (uniq u ⟨hu,by simpa using hwt⟩)

def labels : History M s ≃ ℕ := by
  letI : Infinite (History M s) := infinite M (histories M s)
  exact Classical.choice nonempty_equiv_of_countable

def tree : EventTree M ℕ := relabel M (histories M s) (labels M s)

lemma root_shock : (tree M s).shock (tree M s).root = s := by
  change (histories M s).shock ((labels M s).symm (labels M s (histories M s).root)) = s
  rw [Equiv.symm_apply_apply]
  rfl

end CanonicalTree

namespace Paper
open Statements PaperCE
variable [Nonempty H] [TopologicalSpace S] [DiscreteTopology S] [Countable J]

/-- Theorem 1(c) without any auxiliary family of event trees. -/
theorem theorem1c_canonical (hg : ∀ h, M.gamma h ≤ 2) :
    ∃ P : StateSpace H S → ObservationSpace H,
      Continuous P ∧ (∀ x, ValidObservation (P x)) ∧
      ∀ (T : EventTree M J) z, Equilibrium M T z → Represents M T P z :=
  theorem1c M (CanonicalTree.tree M) (CanonicalTree.root_shock M) hg

/-- Existence and representation for every supplied realized event tree. -/
theorem markov_canonical (T : EventTree M J) (hg : ∀ h, M.gamma h ≤ 2) :
    MarkovConclusion M T :=
  markov_equilibrium M T (CanonicalTree.tree M) (CanonicalTree.root_shock M) hg

end Paper
end MarkovEquilibrium
