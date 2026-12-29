import MarkovEquilibrium.CanonicalTree
import MarkovEquilibrium.Normalize
import MarkovEquilibrium.TwoPV
import MarkovEquilibrium.Sufficiency

/-! Robustness under arbitrary perturbations, including changes of support.
Every finite string has four coordinates. Price and the two monetary
values are extended by zero outside the tree. Euler inequalities are
cross multiplied. No reciprocal price is used in the closed conditions. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Stable
open Model Classical Set Filter Topology PaperCE CanonicalTree TreeProbability
open PrimitiveBounds UniformTightness ContinuationAccounting TwoPV Continuation
set_option maxHeartbeats 1400000
variable {H S J : Type*} [Fintype H] [Fintype S]
variable {M : Economy H S} {T : EventTree M J} {s : S}

abbrev Vec (H S : Type*) := List S → ℝ × (H → ℝ) × (H → ℝ) × (H → ℝ)
def p (x : Vec H S) (l : List S) := (x l).1
def c (x : Vec H S) (l : List S) := (x l).2.1
def W (x : Vec H S) (l : List S) := (x l).2.2.1
def D (x : Vec H S) (l : List S) := (x l).2.2.2

def U (M : Economy H S) (s : S) (x : Vec H S) (l : List S) (i : H) :=
  M.beta ^ l.length * mass M s l * M.taste i (l.headD s) * c x l i ^ (-M.gamma i)

/-- A necessary implication of Definition 2 at the first two generations. -/
def Test (x : Vec H S) : Prop :=
  ∀ a b t : S, 0 < p x [t,a] → 0 < p x [t,b] →
    (∀ i, 0 < W x [a] i) → (∀ i, 0 < W x [b] i) → ∀ i, c x [t,a] i = c x [t,b] i

def K (M : Economy H S) := dividendCap M / slackFloor M

structure Graph (M : Economy H S) (s : S) (x : Vec H S) : Prop where
  unit : p x [] = 1
  price : ∀ l, 0 ≤ p x l ∧ p x l ≤ K M
  cons : ∀ l i, uniformConsumptionFloor M i ≤ c x l i ∧ c x l i ≤ resourceCap M
  wealth : ∀ l i, 0 ≤ W x l i ∧ W x l i ≤ dividendCap M * p x l
  div : ∀ l i, 0 ≤ D x l i ∧ D x l i ≤ dividendCap M * p x l
  clear : ∀ l, p x l * (∑ i, c x l i) = p x l * M.resources (l.headD s)
  budget : ∀ i, W x [] i = D x [] i
  balance : ∀ l i, W x l i = p x l * (c x l i - M.floor i (l.headD s)) +
    ∑ t, W x (t::l) i
  payout : ∀ l i, D x l i = p x l * M.pledgeable i (l.headD s) + ∑ t, D x (t::l) i
  euler : ∀ l t i, U M s x (t::l) i * p x l ≤ U M s x l i * p x (t::l)
  comp : ∀ l t i, U M s x (t::l) i * p x l = U M s x l i * p x (t::l) ∨ W x (t::l) i = 0
  attains : ∀ l t, ∃ i, U M s x (t::l) i * p x l = U M s x l i * p x (t::l)
  test : Test x

def Markov (M : Economy H S) (T : EventTree M J) (z : AllocationPrices H J) : Prop :=
  ∃ f : S × (H → ℝ) → H → ℝ, ∀ n i, f (reducedState M T z n) i = z.consumption i n

def addr (T : EventTree M J) (n : J) : List S :=
  if h : n = T.root then [] else T.shock n :: addr T (T.parent n)
termination_by T.depth n
decreasing_by have := T.depth_parent n h; omega

lemma addr_root (T : EventTree M J) : addr T T.root = [] := by rw [addr,dif_pos rfl]
lemma addr_step {v j : J} (h : j ∈ T.children v) : addr T j = T.shock j :: addr T v := by
  obtain ⟨hn,he⟩ := (T.child_iff _ _).mp h
  rw [addr,dif_neg hn,he]


lemma addr_info (T : EventTree M J) (n : J) :
    (addr T n).headD (T.shock T.root) = T.shock n ∧
    (addr T n).length = T.depth n ∧ mass M (T.shock T.root) (addr T n) = T.probability n := by
  by_cases hn : n = T.root
  · subst n
    simp [addr_root,T.probability_root,T.depth_root,mass]
  have hh := (T.child_iff _ _).mpr (And.intro hn (rfl : T.parent n = T.parent n))
  obtain ⟨h₁,h₂,h₃⟩ := addr_info T (T.parent n)
  rw [addr_step hh,List.length_cons,mass,h₁,h₂,h₃,T.depth_parent _ hn,T.child_probability _ _ hh]
  exact ⟨rfl,rfl,rfl⟩
termination_by T.depth n
decreasing_by have := T.depth_parent n hn; omega

def follow (T : EventTree M J) : List S → J
  | [] => T.root
  | t::l =>
    let v := follow T l
    if h : 0 < M.transition (T.shock v) t then (T.successor v t h).exists.choose else T.root

lemma follow_child {l : List S} {t : S} (h : 0 < M.transition (T.shock (follow T l)) t) :
    follow T (t::l) ∈ T.children (follow T l) ∧ T.shock (follow T (t::l)) = t := by
  rw [follow]
  rw [dif_pos h]
  exact (T.successor _ t h).exists.choose_spec

lemma follow_info (T : EventTree M J) {l : List S} (h : 0 < mass M (T.shock T.root) l) :
    addr T (follow T l) = l := by
  induction l with
  | nil => exact addr_root _
  | cons t l ih =>
    obtain ⟨hl,ht⟩ := step_pos M _ t l h
    have hh := (addr_info T (follow T l)).1
    rw [ih hl] at hh
    rw [hh] at ht
    obtain ⟨hm,hs⟩ := follow_child ht
    rw [addr_step hm,hs,ih hl]

lemma follow_addr (T : EventTree M J) (v : J) : follow T (addr T v) = v := by
  by_cases hv : v = T.root
  · rw [hv,addr_root,follow]
  have hh := (T.child_iff _ _).mpr (And.intro hv (rfl : T.parent v = T.parent v))
  have ih := follow_addr T (T.parent v)
  have hp := child_transition_pos M T hh
  rw [addr_step hh]
  have hm := follow_child (T := T) (l := addr T (T.parent v)) (t := T.shock v)
    (by rwa [ih])
  rw [ih] at hm
  exact (T.successor _ _ hp).unique hm ⟨hh,rfl⟩
termination_by T.depth v
decreasing_by have := T.depth_parent v hv; omega

lemma sum_addr (T : EventTree M J) (v : J) (f : List S → ℝ)
    (hf : ∀ t, M.transition (T.shock v) t = 0 → f (t::addr T v) = 0) :
    (∑ j ∈ T.children v, f (addr T j)) = ∑ t, f (t::addr T v) := by
  calc
    _ = ∑ t ∈ (T.children v).image T.shock, f (t::addr T v) := by
      rw [Finset.sum_image (shock_injective_on_children M T v)]
      exact Finset.sum_congr rfl fun j hj => congrArg f (addr_step hj)
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ ht
      apply hf
      apply le_antisymm _ (M.transition_nonneg _ _)
      by_contra! h
      obtain ⟨m,hm,_⟩ := T.successor v t h
      exact ht (Finset.mem_image.mpr ⟨m,hm.1,hm.2⟩)

end MarkovEquilibrium.Revision.Stable
