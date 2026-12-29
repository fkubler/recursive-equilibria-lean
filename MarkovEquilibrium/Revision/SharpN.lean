import MarkovEquilibrium.Revision.SharpRegular
import MarkovEquilibrium.Revision.SharpDiff

/-! Appendix B.4, Step 10. A common strictly positive perturbation
preserves both selected simple roots and the separating consumptions. -/
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots.Setup
open Model Branch FinitePrimitives Filter Topology Real Set
attribute [local simp] Matrix.cons_val_two
set_option maxHeartbeats 2100000
variable {γ ι : ℝ} (q : Setup γ ι)


theorem condition_N (s : Selection q) {η : ℝ} (hη : 0 < η) (hs : q.Small η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ hε : 0 < ε, @Branches.ConditionN (q.perturb η ε hη hε) := by
  choose k he hk using q.solver s
  have hdiff := q.different s k he (fun i => (hk i).self_of_nhds.1)
  have hbranches := eventually_all.mpr fun i => q.regular_branch s hη hs i (k i) (hk i)
  filter_upwards [hdiff,hbranches] with ε hd hb hε
  choose w c ν hn hv using fun i => hb i hε
  refine ⟨w,c,ν,hn,1,?_⟩
  rw [hv true,hv false]
  exact hd

end MarkovEquilibrium.Revision.ThreeRoots.Setup
