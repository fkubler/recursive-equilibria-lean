import MarkovEquilibrium.Revision.SharpInverse
import MarkovEquilibrium.Revision.SharpSums

/-! Smooth local recovery of the three log prices from actual excess
supplies. This proves nonsingularity of the full branch Jacobian. -/
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots.Setup
open Model Branch FinitePrimitives Filter Topology Real Set
attribute [local simp] Matrix.cons_val_two
set_option maxHeartbeats 2100000
variable {γ ι : ℝ} (q : Setup γ ι)


variable {η ε : ℝ} {i : Bool} {w : Triple} {c ν : Plan}

lemma XY (γ : ℝ) (w : Triple) : Xlog γ w 1 = Ylog γ w * Xlog γ w 2 :=
  (div_mul_cancel₀ _ (Xpos γ w 2).ne').symm

lemma implicit_identity (ε : ℝ) (i : Bool) (w : Triple) :
    q.G ((ε,q.excess ε i w),Ylog γ w) = 0 := by
  let y := Ylog γ w
  let x := Xlog γ w
  have hy : 0 < y := Ypos _ _
  have hx : 0 < x 2 := Xpos _ _ _
  let D := 1+y^(γ-1)
  have hd : 0 < D := add_pos one_pos (rpow_pos_of_pos hy _)
  let N := y^γ+ε
  let B := Btail γ ε y
  have hb : B * D = N := div_mul_cancel₀ _ hd.ne'
  have h₁ : 1+q.d+2*ε-q.excess ε i w 1 = (ε+q.K)/(y*x 2) + B/y := by
    change 1+q.d+2*ε-(1+q.d+2*ε-((ε+q.K)/Xlog γ w 1+B/y)) = _
    rw [sub_sub_cancel,XY]
  have h₂ : 1+(2*ε-q.excess ε i w 2)*q.t = (q.Ω/x 2 + B)*q.t := by
    change 1+(2*ε-(q.Ω+2*ε-(q.Ω/x 2+B)))*q.t = _
    have hq : q.Ω*q.t = 1 := one_div_mul_cancel q.tp.ne'
    linear_combination -hq
  have h₃ : y+y^γ = y*D := by rw [← mul_power γ hy]; unfold D; ring
  change (1+q.d+2*ε-q.excess ε i w 1)*(y+y^γ) - N -
    (ε+q.K)*((1+(2*ε-q.excess ε i w 2)*q.t)*D - q.t*N) = 0
  rw [h₁,h₂,h₃,← hb]
  have ht := q.tp
  unfold Ω
  field_simp
  ring

def restore (ε : ℝ) (i : Bool) (C : Triple) (y : ℝ) : Triple :=
  let u := q.initCoeff ε i/(1+q.d+2*ε-C 0)
  let v := q.Ω/(q.Ω+2*ε-C 2-Btail γ ε y)
  ![γ*log u,γ*log (y*v),γ*log v]

include q in
lemma Xlog_log (w : Triple) (t : I) : γ * log (Xlog γ w t) = w t := by
  change γ * log ((exp (w t)) ^ (1/γ)) = _
  rw [Real.log_rpow (exp_pos _),Real.log_exp,← mul_assoc,mul_one_div_cancel q.risk_pos.ne',one_mul]

lemma exact_recovery (hε : 0 < ε) (i : Bool) (w : Triple) :
    q.restore ε i (q.excess ε i w) (Ylog γ w) = w := by
  have hu : q.initCoeff ε i/(1+q.d+2*ε-q.excess ε i w 0) = Xlog γ w 0 := by
    change q.initCoeff ε i / (_-(_-q.initCoeff ε i/Xlog γ w 0)) = _
    rw [sub_sub_cancel,div_div_cancel₀ (show q.initCoeff ε i ≠ 0 from
      (add_pos (mul_pos (by norm_num) (q.J_pos i)) hε).ne')]
  have hv : q.Ω/(q.Ω+2*ε-q.excess ε i w 2-Btail γ ε (Ylog γ w)) = Xlog γ w 2 := by
    change q.Ω/(q.Ω+2*ε-(q.Ω+2*ε-(q.Ω/Xlog γ w 2+Btail γ ε (Ylog γ w)))-Btail γ ε (Ylog γ w)) = _
    rw [sub_sub_cancel,add_sub_cancel_right,div_div_cancel₀ q.pos.ne']
  unfold restore
  dsimp only
  rw [hu,hv,← XY,q.Xlog_log,q.Xlog_log,q.Xlog_log]
  funext t
  fin_cases t <;> rfl


lemma restore_diff (hε : 0 < ε) (hw : q.excess ε i w = 0) :
    DifferentiableAt ℝ (fun z : Triple × ℝ => q.restore ε i z.1 z.2) (0,Ylog γ w) := by
  let z₀ : Triple × ℝ := (0,Ylog γ w)
  let d₀ := fun z : Triple × ℝ => 1+q.d+2*ε-z.1 0
  let d₂ := fun z : Triple × ℝ => q.Ω+2*ε-z.1 2-Btail γ ε z.2
  have h₀ : 0 < d₀ z₀ := by
    change 0 < 1+q.d+2*ε-0
    have hd := q.dp
    rw [sub_zero]
    positivity
  have h₂ : 0 < d₂ z₀ := by
    have he := congrFun hw 2
    change q.Ω+2*ε-(q.Ω/Xlog γ w 2+Btail γ ε (Ylog γ w)) = 0 at he
    change 0 < q.Ω+2*ε-0-Btail γ ε (Ylog γ w)
    linarith only [he,div_pos q.pos (Xpos γ w 2)]
  have h₀d : DifferentiableAt ℝ d₀ z₀ := by unfold d₀; fun_prop
  have h₂d : DifferentiableAt ℝ d₂ z₀ := by
    have hb : ContDiffAt ℝ 1 (fun z : Triple × ℝ => Btail γ ε z.2) z₀ :=
      (Bsmooth γ (Ypos γ w)).comp (f := fun z : Triple × ℝ => (ε,z.2)) z₀
        (contDiffAt_const.prodMk contDiffAt_snd)
    exact DifferentiableAt.sub (by fun_prop) (hb.differentiableAt le_rfl)
  have hp : 0 < q.initCoeff ε i := add_pos (mul_pos (by norm_num) (q.J_pos i)) hε
  have hu : DifferentiableAt ℝ (fun z => q.initCoeff ε i / d₀ z) z₀ :=
    by simpa only [div_eq_mul_inv] using (h₀d.inv h₀.ne').const_mul (q.initCoeff ε i)
  have hv : DifferentiableAt ℝ (fun z => q.Ω / d₂ z) z₀ :=
    by simpa only [div_eq_mul_inv] using (h₂d.inv h₂.ne').const_mul q.Ω
  apply differentiableAt_pi.mpr
  intro t
  fin_cases t
  · exact (hu.log (div_pos hp h₀).ne').const_mul γ
  · exact ((differentiableAt_snd.mul hv).log (mul_pos (Ypos γ w) (div_pos q.pos h₂)).ne').const_mul γ
  · exact (hv.log (div_pos q.pos h₂).ne').const_mul γ


def Correct (k : Param → ℝ) (z : Param × ℝ) : Prop :=
  ContDiffAt ℝ 1 k z.1 ∧ (q.G z = 0 → z.2 = k z.1)

/-- Local inverses, applied to the actual demand system around any
strict clearing point. -/
lemma regular (hη : 0 < η) (hε : 0 < ε)
    (hk : FiniteKKT (q.M hη hε i) (expPrice w).val c ν)
    (hc : IsFiniteClearing (q.M hη hε i) (expPrice w).val c)
    (hb : StrictB (q.M hη hε i) (expPrice w).val c ν)
    (k : Param → ℝ) (hm : ∀ᶠ z in 𝓝 (((ε,0):Param),Ylog γ w), q.Correct k z) :
    Ylog γ w = k (ε,0) ∧ w = q.restore ε i 0 (k (ε,0)) ∧
      jacDet (logResidual (q.M hη hε i)) w ≠ 0 := by
  let F := logResidual (q.M hη hε i)
  have he : F =ᶠ[𝓝 w] q.excess ε i := q.actual_excess hη hε hk hc hb
  have hz : F w = 0 := (logResidual_zero_iff _ _).mpr ⟨_,hc⟩
  have hw : q.excess ε i w = 0 := he.eq_of_nhds.symm.trans hz
  have hf : DifferentiableAt ℝ F w :=
    ((q.excess_smooth _ _ _).differentiableAt le_rfl).congr_of_eventuallyEq he
  have hy : Ylog γ w = k (ε,0) := hm.self_of_nhds.2 (by
    rw [← hw]
    exact q.implicit_identity ε i w)
  refine ⟨hy,?_,?_⟩
  · rw [← hy,← hw,q.exact_recovery hε]
  let L := fun C : Triple => q.restore ε i C (k (ε,C))
  have hd : DifferentiableAt ℝ L 0 := by
    have h₁ : DifferentiableAt ℝ (fun C : Triple => k (ε,C)) 0 :=
      (hm.self_of_nhds.1.differentiableAt le_rfl).comp (f := fun C => (ε,C)) 0
        ((differentiableAt_const _).prodMk differentiableAt_id)
    have h₂ := q.restore_diff hε hw
    rw [hy] at h₂
    exact h₂.comp (f := fun C => (C,k (ε,C))) (0:Triple) (differentiableAt_id.prodMk h₁)
  apply det_of_local_recovery F L w hf hz hd
  have ht : Tendsto (fun u => ((ε,F u),Ylog γ u)) (𝓝 w) (𝓝 ((ε,(0:Triple)),Ylog γ w)) := by
    rw [← hz]
    exact (tendsto_const_nhds.prodMk_nhds hf.continuousAt.tendsto).prodMk_nhds
      (Ydiff γ w).continuousAt.tendsto
  filter_upwards [he,ht.eventually hm] with u hu hu'
  have hu'' : Ylog γ u = k (ε,F u) := hu'.2 (by
    rw [hu]
    exact q.implicit_identity ε i u)
  unfold L
  rw [← hu'',hu,q.exact_recovery hε]

end MarkovEquilibrium.Revision.ThreeRoots.Setup
