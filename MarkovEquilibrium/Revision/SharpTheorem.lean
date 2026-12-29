import MarkovEquilibrium.Revision.SharpFinish
import MarkovEquilibrium.Revision.SharpN

/-! Theorem 4. Sharpness for every real γ > 2 and every H ≥ 3,
including robustness under perturbations of the transition matrix. -/
noncomputable section
namespace MarkovEquilibrium.Revision
open Model Branch Stable

theorem theorem4 (γ ι : ℝ) (n : ℕ) (hg : 2 < γ) (hn : 3 ≤ n) (h0 : 0 ≤ ι)
    (hi : ι < (1-2/γ)^2) :
    ∃ (N : Economy (Fin n) Shock) (U : EventTree N Node) (κ : ℝ),
      0 < κ ∧ (∀ j, N.gamma j = γ) ∧
      (∀ s, ι < N.slack s / N.resources s) ∧ Branches.Counterexample N U κ ∧
      U.toRootedTree = arbo ∧ U.shock = which ∧ N.transition = prob ∧
      Robust N (U.shock U.root) := by
  obtain ⟨q,⟨s⟩⟩ := ThreeRoots.exists_selection hg h0 hi
  obtain ⟨η,hη,hs⟩ := q.small_exists
  exact q.realize hη (q.condition_N s hη hs) hi n hn

end MarkovEquilibrium.Revision
