import MarkovEquilibrium.Revision.SharpChoice
import MarkovEquilibrium.Revision.SharpEffective

/-! The two shortfalls lie strictly between the central and outer
wealth levels. This selects opposite outer roots in the two branches. -/
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots
open Filter Set Topology
set_option maxHeartbeats 2400000

variable {γ ι : ℝ}

theorem exists_selection (hg : 2 < γ) (h0 : 0 ≤ ι) (hi : ι < (1-2/γ)^2) :
    ∃ q : Setup γ ι, Nonempty (Selection q) := by
  obtain ⟨q⟩ := cusp_exists hg hi
  have h₁ : ι < 1 := q.share.trans ((div_lt_one (by linarith [q.dp] : 0 < 1+q.d)).mpr (by linarith))
  let θ := (1-ι)/2
  have hp : 0 < θ := by unfold θ; linarith
  have hs : θ < 1-ι := by unfold θ; linarith
  obtain ⟨l,u,hl,hlc,hcu,he⟩ := q.effective hp (by linarith)
  obtain ⟨e,⟨hbar,ha,hc⟩,hd,ht,hd',hr,a,b,hal,hbu,hψ,hb⟩ :=
    ((he.filter_mono nhdsWithin_le_nhds).and (q.near hl hlc hcu)).exists
  let v : Setup γ ι :=
    ⟨q.D e,q.T e,q.K,θ,q.c,1,1,hg,h0,hd,ht,q.kp,hp,q.cp,one_pos,one_pos,hd',hs,hr⟩
  have aI : a ∈ Ioo l u := ⟨hal,hb.ac.trans hcu⟩
  have bI : b ∈ Ioo l u := ⟨hlc.trans hb.cb,hbu⟩
  have mI : q.c ∈ Ioo l u := ⟨hlc,hcu⟩
  have domain : ψ γ q.c < v.Ω := (psi_below q.cp).trans v.dom
  have hx : 0 < v.xa q.c := one_div_pos.mpr (Setup.gp domain)
  have hA : 0 < v.ae q.c := by
    rw [Setup.ae_root q.cp hb.rc]
    exact mul_pos (Real.rpow_pos_of_pos hx _) (mul_pos hp (sub_pos.mpr (psi_below q.cp)))
  have hC : 0 < v.effectiveC q.c := by
    rw [Setup.ce_root q.cp hb.rc,Setup.wc]
    have htc := v.theta
    have hΩ := v.pos
    have hdv := v.dp
    have hpc := q.cp
    have hpψ : 0 < ψ γ q.c := psi_p hpc
    positivity


  obtain ⟨s₁,hs₁,hs₁'⟩ := exists_between (hc mI bI hb.cb)
  obtain ⟨s₂,hs₂,hs₂'⟩ := exists_between (ha aI mI hb.ac)
  let w : Setup γ ι :=
    ⟨q.D e,q.T e,q.K,θ,q.c,s₁,s₂,hg,h0,hd,ht,q.kp,hp,q.cp,hC.trans hs₁,hA.trans hs₂,hd',hs,hr⟩
  have H : Criteria w a q.c b := by
    refine ⟨hb,hψ,fun y hy => hbar y ⟨hal.trans_le hy.1,hy.2.trans_lt hbu⟩,
      fun y hy => ?_,hs₁',fun y hy => ?_,hs₂'⟩
    · exact (hc.monotoneOn (show y ∈ Ioo l u from ⟨hal.trans_le hy.1,hy.2.trans_lt hcu⟩)
        mI hy.2).trans_lt hs₁
    · exact (ha.antitoneOn mI (show y ∈ Ioo l u from ⟨hlc.trans_le hy.1,hy.2.trans_lt hbu⟩)
        hy.1).trans_lt hs₂
  exact ⟨w,⟨H.selection⟩⟩

end MarkovEquilibrium.Revision.ThreeRoots
