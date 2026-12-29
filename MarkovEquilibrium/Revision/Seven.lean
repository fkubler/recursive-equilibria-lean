import MarkovEquilibrium.Revision.SevenFloor
import MarkovEquilibrium.Revision.SevenSupport

/-! Parts (b) and (c) for the same rational seven-shock economy.
The collision theorem is about this particular competitive equilibrium. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven
open Model Shock Filter Topology
set_option maxHeartbeats 2600000

lemma nearby : ∀ᶠ v in 𝓝 v₀, ∃ r : Run, r.v = v ∧ (v ≠ v₀ → r.x ≠ 1) := by
  obtain ⟨X,y,z,hX,hy,hz,hX',hy',hz',he⟩ := returns
  let V := fun t => changeFloor t (y t) (z t)
  obtain ⟨hv,hm⟩ := varies hy hz hy' hz'
  change V 1 = v₀ at hv
  change map V (𝓝 1) = 𝓝 v₀ at hm
  have cv : ContinuousAt V 1 := by
    rw [ContinuousAt,Tendsto,hm,hv]
  have cx := hX'.hasDerivAt.continuousAt
  have cy := hy'.hasDerivAt.continuousAt
  have cz := hz'.hasDerivAt.continuousAt
  have hi := continuousAt_id (x := (1:ℝ))
  have lt {f g : ℝ → ℝ} (hf : ContinuousAt f 1) (hg : ContinuousAt g 1)
      (h : f 1 < g 1) : ∀ᶠ t in 𝓝 (1:ℝ), f t < g t :=
    hf.eventually_lt hg h
  have pos {f : ℝ → ℝ} (hf : ContinuousAt f 1) (h : 0 < f 1) :
      ∀ᶠ t in 𝓝 (1:ℝ), 0 < f t := hf.eventually (lt_mem_nhds h)
  have ab : ContinuousAt (fun t => A b (y t) (V t)) 1 := by
    have hp : 0 < y 1 := by rw [hy]; norm_num
    have hu := u_pos b
    simp only [A,m,C,if_false,Bool.false_eq_true,floor]
    fun_prop (disch := positivity)
  have ac := (dA c one_pos).hasDerivAt.continuousAt
  have aC := ((dA c (show 0 < X 1 by rw [hX]; norm_num)).hasDerivAt.continuousAt).comp cx
  have bc := (dB c one_pos).hasDerivAt.continuousAt
  have bC := ((dB c (show 0 < X 1 by rw [hX]; norm_num)).hasDerivAt.continuousAt).comp cx
  have af := ((dA f (show 0 < z 1 by rw [hz]; norm_num)).hasDerivAt.continuousAt).comp cz
  have sx := (dσ one_pos).hasDerivAt.continuousAt
  have sX := ((dσ (show 0 < X 1 by rw [hX]; norm_num)).hasDerivAt.continuousAt).comp cx

  rw [← hm,eventually_map]
  filter_upwards [he,pos cv (by rw [hv]; exact base.feasible.1),
    lt cv (continuousAt_const (y := 1 - floor 0 b true)) (by rw [hv]; exact base.feasible.2),
    lt (continuousAt_const (y := (921/1000:ℝ))) hi (by norm_num),
    lt hi cx (by rw [hX]; norm_num),
    lt (continuousAt_const (y := (1:ℝ))) cx (by rw [hX]; norm_num),
    lt (continuousAt_const (y := (4/5:ℝ))) cy (by rw [hy]; norm_num),
    lt cy (continuousAt_const (y := (921/1000:ℝ))) (by rw [hy]; norm_num),
    pos cz (by rw [hz]; norm_num),
    lt cz (continuousAt_const (y := (4/5:ℝ))) (by rw [hz]; norm_num),
    pos ac base.ac,pos aC (by simp only [Function.comp_apply,hX]; exact base.aC),
    pos bc base.bc,pos bC (by simp only [Function.comp_apply,hX]; exact base.bC),
    pos sx base.sx,pos sX (by simp only [Function.comp_apply,hX]; exact base.sX),
    pos ab (by rw [hy,hv]; exact base.ab),
    pos af (by simp only [Function.comp_apply,hz]; exact base.af)] with
    t h vp vu xl xX xh yl yu zl zu a₁ a₂ b₁ b₂ s₁ s₂ ab' af'
  have hp : 0 < y t := by linarith
  have hw : 0 < coef (y t) := mul_pos (by norm_num [ρ,α,P])
    (mul_pos (by norm_num) (div_pos (m_pos _ hp) (pow_pos hp _)))
  exact ⟨⟨V t,t,X t,y t,z t,⟨vp,vu⟩,xl,xX,xh,
          yl,yu,zl,zu,a₁,a₂,b₁,b₂,s₁,s₂,ab',af',calc_floor _ _ _ hw.ne',h.1,h.2.1,h.2.2⟩,
    rfl,fun hh ht => hh ((congrArg V ht).trans hv)⟩

theorem theorem3c : ∃ ε : ℝ, 0 < ε ∧ ∀ v : ℝ, v ≠ v₀ → |v - v₀| < ε →
    ∃ r : Run, r.v = v ∧ r.Markov r.plan ∧ (Support r.E r.T r.plan).Finite := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp nearby
  refine ⟨ε,hε,fun v hv ht => ?_⟩
  obtain ⟨r,hr,hx⟩ := h (show dist v v₀ < ε by rwa [Real.dist_eq])
  exact ⟨r,hr,r.markov (hx hv), r.finite⟩

end MarkovEquilibrium.Revision.Seven
