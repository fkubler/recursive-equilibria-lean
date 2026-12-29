import MarkovEquilibrium.Revision.BranchRobust
import MarkovEquilibrium.Revision.SharpApproach
import MarkovEquilibrium.Revision.SharpSelect

/-! The strictly positive perturbation preserves the share constraint at
all three dates. Choose it simultaneously with the branch condition. -/
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots.Setup
open Model Branch Stable Filter Topology

theorem realize {γ ι : ℝ} (q : Setup γ ι) {η : ℝ} (hη : 0 < η)
    (hN : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ hε : 0 < ε, @Branches.ConditionN (q.perturb η ε hη hε))
    (hi : ι < (1-2/γ)^2) (n : ℕ) (hn : 3 ≤ n) :
    ∃ (N : Economy (Fin n) Shock) (U : EventTree N Node) (κ : ℝ),
      0 < κ ∧ (∀ j, N.gamma j = γ) ∧
      (∀ s, ι < N.slack s / N.resources s) ∧ Branches.Counterexample N U κ ∧
      U.toRootedTree = arbo ∧ U.shock = which ∧ N.transition = prob ∧
      Robust N (U.shock U.root) := by
  have pos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,hc,hs⟩ := (pos.and (hN.and (q.share_near hη))).exists
  exact @Branches.theorem4_conditional (q.perturb η ε hη hε) (hc hε)
    n hn ι q.nn hi (hs hε)

end MarkovEquilibrium.Revision.ThreeRoots.Setup
