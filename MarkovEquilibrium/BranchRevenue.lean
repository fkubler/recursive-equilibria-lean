import MarkovEquilibrium.BranchNearby
import MarkovEquilibrium.BranchAttach
import MarkovEquilibrium.BranchBudget

/-! # Both branch solutions and post-root payments -/
noncomputable section
namespace MarkovEquilibrium.Branch
open scoped BigOperators

def Both (x : Triple) (z : Bool → BranchResult) : Prop := ∀ i, SolvesBranch i x (z i)

def revenue (z : Bool → BranchResult) (h : I) : ℝ :=
  ∑ i : Bool, ∑ t : I, (z i).1 t * ((z i).2 h t - (endow i h t + divd i t / 3))

def calibrated (z : Pair) (i : Bool) : BranchResult :=
  (prices i (z.y i),consumption i (z.y i))

theorem revenue_calibrated (z : Pair) : revenue (calibrated z) = Ystar z := by
  funext h
  simp [revenue,calibrated,Ystar,post,add_comm]

end MarkovEquilibrium.Branch
