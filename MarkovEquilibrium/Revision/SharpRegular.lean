import MarkovEquilibrium.Revision.SharpRecover
import MarkovEquilibrium.Revision.SharpApproach
import MarkovEquilibrium.Revision.BranchLocal

/-! Uniform validity of the local excess-supply inverse at all actual
clearings, by compactness and the selection theorem. -/
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots.Setup
open Model Branch FinitePrimitives Filter Topology Real Set
attribute [local simp] Matrix.cons_val_two
set_option maxHeartbeats 2100000
variable {γ ι : ℝ} (q : Setup γ ι)


lemma log_coord {N : FiniteEconomy I I} {p : Triple} {c : Plan}
    (hc : IsFiniteClearing N p c) :
    ∃ (w : Triple) (ν : Plan), (expPrice w).val = p ∧
      IsFiniteClearing N (expPrice w).val c ∧ FiniteKKT N (expPrice w).val c ν := by
  let w := fun t => Real.log (p t)
  have he : (expPrice w).val = p := funext fun t => Real.exp_log (hc.1 t)
  have hc' : IsFiniteClearing N (expPrice w).val c := he.symm ▸ hc
  obtain ⟨ν,hk⟩ := demand_has_kkt N (expPrice w)
  rw [actual_demand hc'] at hk
  exact ⟨w,ν,he,hc',hk⟩

lemma regular_branch (s : Selection q) {η : ℝ} (hη : 0 < η) (hs : q.Small η)
    (i : Bool) (k : Param → ℝ)
    (hm : ∀ᶠ z in 𝓝 ((0:Param),s.y i), q.Correct k z) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ hε : 0 < ε, ∃ (w : Triple) (c ν : Plan),
      BranchCondition (q.M hη hε i) w c ν ∧
      c 1 1 = Btail γ ε (k (ε,0)) / k (ε,0) := by
  obtain ⟨U,hu,D,hd,hsb⟩ := mem_nhds_prod_iff.mp hm.eventually_nhds
  have ht : Tendsto (fun ε : ℝ => ((ε,0):Param)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  filter_upwards [q.approach s η hη hs i hd,ht.eventually (eventually_mem_set.mpr hu)]
    with ε ha hu' hε
  let N := q.M hη hε i

  have local_result (w : Triple) (c ν : Plan)
      (hc : IsFiniteClearing N (expPrice w).val c) (hk : FiniteKKT N (expPrice w).val c ν) :
      StrictB N (expPrice w).val c ν ∧ Ylog γ w = k (ε,0) ∧
      w = q.restore ε i 0 (k (ε,0)) ∧ jacDet (logResidual N) w ≠ 0 := by
    obtain ⟨hb,ho,hy⟩ := ha hε _ _ _ hk hc
    have hstrict : StrictB N (expPrice w).val c ν := ⟨hb,ho⟩
    have hv : ∀ᶠ z in 𝓝 (((ε,0):Param),Ylog γ w), q.Correct k z :=
      hsb (show (((ε,0):Param),Ylog γ w) ∈ U ×ˢ D from ⟨hu',hy⟩)
    exact ⟨hstrict,q.regular hη hε hk hc hstrict k hv⟩
  obtain ⟨p,c,hc⟩ := finite_clearing_exists N
  obtain ⟨w,ν,_,hc',hk⟩ := log_coord hc
  obtain ⟨hb,hy,hw,hj⟩ := local_result w c ν hc' hk
  refine ⟨w,c,ν,⟨hc',?_,hk,hb.1,hb.2,hj⟩,?_⟩
  · intro p' d hd
    obtain ⟨u,ξ,he,hd',hk'⟩ := log_coord hd
    have hu : u = w := (local_result u d ξ hd' hk').2.2.1.trans hw.symm
    subst u
    exact ⟨he.symm,(actual_demand hd').symm.trans (actual_demand hc')⟩
  · have hv := (q.demand_sums hη hε hk hb).2.2.2
    rw [← hy]
    exact hv

end MarkovEquilibrium.Revision.ThreeRoots.Setup
