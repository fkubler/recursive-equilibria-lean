import MarkovEquilibrium.Revision.MixedData

/-! The event tree. `exit n k` is the k-th date of the absorbing tail
entered after the n-th visit to A. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Mixed
open Model Shock

inductive Node
  | visit (n : ℕ)
  | back (n : ℕ)
  | exit (n k : ℕ)
  deriving DecidableEq, Countable
open Node

def prev : Node → Node
  | visit 0 => visit 0
  | visit (n+1) => back n
  | back n => visit n
  | exit n 0 => visit n
  | exit n (k+1) => exit n k
def level : Node → ℕ
  | visit n => 2*n
  | back n => 2*n+1
  | exit n k => 2*n+1+k
def state : Node → Shock
  | visit _ => a
  | back _ => b
  | exit _ _ => c
def prob : Node → ℝ
  | visit n => (1/40)^n
  | back n => (1/40)^(n+1)
  | exit n _ => (1/40)^n * (39/40)
def kids : Node → Finset Node
  | visit n => {back n, exit n 0}
  | back n => {visit (n+1)}
  | exit n k => {exit n (k+1)}

lemma edge (n m : Node) : m ∈ kids n ↔ m ≠ visit 0 ∧ prev m = n := by
  cases n <;> rcases m with (_|_|_) <;> (rename_i t; cases t <;> simp [kids,prev])

def T : EventTree E Node where
  root := visit 0
  parent := prev
  depth := level
  parent_root := rfl
  depth_root := rfl
  depth_eq_zero := by
    rintro (n|n|n) h <;> simp [level] at h ⊢ <;> omega
  depth_parent := by
    rintro (n|n|n) h
    · cases n <;> simp [prev,level] at h ⊢ <;> omega
    · simp [level,prev]
    · rename_i k
      cases k <;> simp [level,prev] <;> omega
  shock := state
  probability := prob
  probability_pos := by intro n; cases n <;> simp only [prob] <;> positivity
  probability_root := by simp [prob]
  children := kids
  child_iff := edge
  child_probability := by
    intro n m hm
    change prob m = prob n * P (state n) (state m)
    cases n <;> simp [kids] at hm
    · rcases hm with rfl | rfl <;> simp [prob,state,P,pow_succ]
    · subst m
      simp [prob,state,P]
    · subst m
      simp [prob,state,P]
  successor := by
    intro n s hs
    change 0 < P (state n) s at hs
    cases n <;> cases s <;> norm_num [state,P] at hs
    all_goals simp [kids,state,ExistsUnique]

lemma disc_back (n : ℕ) : discountProbability E T (back n) =
    discountProbability E T (visit n) / 50 := by
  change (4/5:ℝ)^(2*n+1) * (1/40)^(n+1) = (4/5:ℝ)^(2*n) * (1/40)^n / 50
  rw [pow_succ, pow_succ]
  ring
lemma disc_visit (n : ℕ) : discountProbability E T (visit (n+1)) =
    discountProbability E T (back n) * (4/5) := by
  change (4/5:ℝ)^(2*(n+1)) * (1/40)^(n+1) = (4/5:ℝ)^(2*n+1) * (1/40)^(n+1) * (4/5)
  rw [show 2*(n+1) = 2*n+1+1 by omega, pow_succ _ (2*n+1)]
  ring
lemma disc_exit (n : ℕ) : discountProbability E T (exit n 0) =
    discountProbability E T (visit n) * (39/50) := by
  change (4/5:ℝ)^(2*n+1) * ((1/40)^n * (39/40)) = (4/5:ℝ)^(2*n) * (1/40)^n * (39/50)
  rw [pow_succ]
  ring
lemma disc_tail (n k : ℕ) : discountProbability E T (exit n (k+1)) =
    discountProbability E T (exit n k) * (4/5) := by
  change (4/5:ℝ)^(2*n+1+(k+1)) * ((1/40)^n * (39/40)) =
    (4/5:ℝ)^(2*n+1+k) * ((1/40)^n * (39/40)) * (4/5)
  rw [← Nat.add_assoc, pow_succ _ (2*n+1+k)]
  ring

end MarkovEquilibrium.Revision.Mixed
