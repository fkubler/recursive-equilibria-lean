import MarkovEquilibrium.Revision.ThreeRoots

/-! The central root can be kept fixed during the perturbation. The
other two converge to it. This is a direct parametrization of the cusp,
using two coefficients of the cleared equation as parameters. -/
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots
open Filter Set Topology
set_option maxHeartbeats 2400000

structure Cusp (γ ι : ℝ) where
  c : ℝ
  d : ℝ
  t : ℝ
  K : ℝ
  risk : 2 < γ
  cp : 0 < c
  dp : 0 < d
  tp : 0 < t
  kp : 0 < K
  share : ι < d/(1+d)
  small : 2*γ*t*c < 1
  zero : residual γ d t K c = 0
  flat : first γ d t K c = 0
  inflect : (d+K*t)*γ*c = K*(γ-2)

variable {γ ι : ℝ}

theorem cusp_exists (hg : 2 < γ) (hi : ι < (1-2/γ)^2) : Nonempty (Cusp γ ι) := by
  have hp : 0 < γ := by linarith
  have h1 : 0 < γ-1 := by linarith
  have h2 : 0 < γ-2 := by linarith
  let u := γ/(γ-2)
  have hu : 0 < u := div_pos hp h2
  have hu1 : 1 < u := (one_lt_div h2).mpr (by linarith)
  let x := u ^ (γ-1)⁻¹
  have hx : 0 < x := Real.rpow_pos_of_pos hu _
  have hx1 : x^(γ-1) = u := by
    unfold x
    rw [← Real.rpow_mul hu.le, inv_mul_cancel₀ h1.ne', Real.rpow_one]
  have hx2 : x^(γ-2) = u/x := by
    rw [eq_div_iff hx.ne',mul_comm,← hx1]
    simpa only [show γ-1-1 = γ-2 by ring] using mul_power (γ-1) hx
  have hd0 : 0 < limitD γ := by unfold limitD; positivity
  have hs : limitD γ * (u^2-1) = 1 := by
    unfold limitD u
    field_simp
    <;> ring
  let k := fun d => (1+d)*x/u
  let T := fun d => ((1+d)/u^2-d) / k d
  have hk0 : 0 < k (limitD γ) := by unfold k; positivity
  have ht0 : T (limitD γ) = 0 := by
    unfold T
    rw [sub_eq_zero.mpr (show (1+limitD γ)/u^2 = limitD γ from
      (div_eq_iff (by positivity)).mpr (by linarith)),zero_div]
  have hc : ContinuousAt (fun d => 2*γ*T d*x) (limitD γ) := by
    unfold T k
    fun_prop (disch := positivity)
  have hcf : ContinuousAt (fun d : ℝ => d/(1+d)) (limitD γ) := by
    fun_prop (disch := positivity)


  rw [← limit_share hg] at hi
  have env : ∀ᶠ d in 𝓝 (limitD γ), 0 < d ∧ ι < d/(1+d) ∧ 2*γ*T d*x < 1 :=
    (eventually_gt_nhds hd0).and ((hcf.eventually (lt_mem_nhds hi)).and
      (hc.eventually (gt_mem_nhds (by dsimp only; rw [ht0]; norm_num))))
  obtain ⟨d,hlt,hd,hi',ht⟩ := ((show ∀ᶠ d in 𝓝[<] (limitD γ), d < limitD γ from
    self_mem_nhdsWithin).and (env.filter_mono nhdsWithin_le_nhds)).exists
  have hk : 0 < k d := by unfold k; positivity
  have hpos : 0 < T d := by
    apply div_pos _ hk
    rw [sub_pos,lt_div_iff₀ (by positivity)]
    have h := mul_lt_mul_of_pos_right hlt (show 0 < u^2-1 by nlinarith)
    linarith
  have ht' : d+k d*T d = (1+d)/u^2 := by
    unfold T
    rw [mul_div_cancel₀ _ hk.ne']
    ring
  refine ⟨⟨x,d,T d,k d,hg,hx,hd,hpos,hk,hi',ht,?_,?_,?_⟩⟩
  · rw [residual,ht',← mul_power γ hx,hx1]
    unfold k
    field_simp
    <;> ring
  · rw [first,ht',hx1,hx2]
    unfold k u
    field_simp
    <;> ring
  · rw [ht']
    unfold k u
    field_simp
    <;> ring

namespace Cusp
variable (q : Cusp γ ι)
def D (e : ℝ) := q.d + e
def T (e : ℝ) := q.t - (1+1/q.c^(γ-1))*e/q.K

lemma shift (e : ℝ) : q.D e + q.K*q.T e = q.d + q.K*q.t - e/q.c^(γ-1) := by
  have hc := (Real.rpow_pos_of_pos q.cp (γ-1)).ne'
  have hk := q.kp.ne'
  unfold D T
  field_simp
  <;> ring

lemma middle_zero (e : ℝ) : residual γ (q.D e) (q.T e) q.K q.c = 0 := by
  have hs := q.zero
  rw [residual,← mul_power γ q.cp] at hs
  rw [residual,← mul_power γ q.cp,shift,D]
  have hc := (Real.rpow_pos_of_pos q.cp (γ-1)).ne'
  have eq : e/q.c^(γ-1) * (q.c * q.c^(γ-1)) = e*q.c := by field_simp; ring
  rw [sub_mul,eq]
  linarith


lemma middle_negative {e : ℝ} (he : 0 < e) : first γ (q.D e) (q.T e) q.K q.c < 0 := by
  have h := q.flat
  rw [first] at h
  rw [first,shift,D]
  have hc := (Real.rpow_pos_of_pos q.cp (γ-1)).ne'
  have eq : e/q.c^(γ-1) * γ * q.c^(γ-1) = e*γ := by field_simp
  rw [sub_mul, sub_mul,eq]
  linarith only [h,he,mul_lt_mul_of_pos_right q.risk he]

lemma mvt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ z ∈ Ioo a b, second γ q.d q.t q.K z =
      (first γ q.d q.t q.K b - first γ q.d q.t q.K a)/(b-a) :=
  exists_hasDerivAt_eq_slope _ _ hab
    (fun _ hu => (derivative₂ γ q.d q.t q.K (ha.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun _ hu => derivative₂ γ q.d q.t q.K (ha.trans hu.1))

lemma positive_first {y : ℝ} (hy : 0 < y) (hne : y ≠ q.c) : 0 < first γ q.d q.t q.K y := by
  have hg := q.risk
  have h : 0 < (q.d+q.K*q.t)*γ := mul_pos (add_pos q.dp (mul_pos q.kp q.tp)) (by linarith)
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · obtain ⟨z,hz,he⟩ := q.mvt hy hlt
    rw [second,← q.inflect, q.flat,eq_div_iff (sub_pos.mpr hlt).ne'] at he
    have hh := mul_pos (show 0 < γ-1 by linarith) (Real.rpow_pos_of_pos (hy.trans hz.1) (γ-3))
    have hneg := sub_neg.mpr (mul_lt_mul_of_pos_left hz.2 h)
    linarith only [he,mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hh hneg) (sub_pos.mpr hlt)]
  obtain ⟨z,hz,he⟩ := q.mvt q.cp hlt
  rw [second,← q.inflect, q.flat,eq_div_iff (sub_pos.mpr hlt).ne'] at he
  have hh := mul_pos (show 0 < γ-1 by linarith) (Real.rpow_pos_of_pos (q.cp.trans hz.1) (γ-3))
  have hpos := sub_pos.mpr (mul_lt_mul_of_pos_left hz.1 h)
  linarith only [he,mul_pos (mul_pos hh hpos) (sub_pos.mpr hlt)]


lemma outside {a b : ℝ} (ha : 0 < a) (hac : a < q.c) (hcb : q.c < b) :
    residual γ q.d q.t q.K a < 0 ∧ 0 < residual γ q.d q.t q.K b := by
  have h (u v : ℝ) (hu : 0 < u) (huv : u < v) :
      ∃ z ∈ Ioo u v, first γ q.d q.t q.K z =
        (residual γ q.d q.t q.K v - residual γ q.d q.t q.K u) / (v-u) :=
    exists_hasDerivAt_eq_slope _ _ huv
      (fun _ hw => (derivative γ q.d q.t q.K (hu.trans_le hw.1)).continuousAt.continuousWithinAt)
      (fun _ hw => derivative γ q.d q.t q.K (hu.trans hw.1))
  obtain ⟨x,hx,ex⟩ := h _ _ ha hac
  obtain ⟨y,hy,ey⟩ := h _ _ q.cp hcb
  rw [q.zero,eq_div_iff (sub_pos.mpr hac).ne'] at ex
  rw [q.zero,eq_div_iff (sub_pos.mpr hcb).ne'] at ey
  constructor
  · linarith only [ex,mul_pos (q.positive_first (ha.trans hx.1) hx.2.ne) (sub_pos.mpr hac)]
  · linarith only [ey,mul_pos (q.positive_first (q.cp.trans hy.1) hy.1.ne') (sub_pos.mpr hcb)]

lemma cont_D : Continuous q.D := continuous_const.add continuous_id
lemma cont_T : Continuous q.T := by unfold T; fun_prop
@[simp] lemma D_zero : q.D 0 = q.d := by simp [D]
@[simp] lemma T_zero : q.T 0 = q.t := by simp [T]

lemma res_lim (x : ℝ) :
    Tendsto (fun e => residual γ (q.D e) (q.T e) q.K x) (𝓝 0)
      (𝓝 (residual γ q.d q.t q.K x)) := by
  have h : Continuous (fun e => residual γ (q.D e) (q.T e) q.K x) := by
    have := q.cont_T
    have := q.cont_D
    unfold residual D T
    fun_prop
  simpa using h.tendsto 0

end Cusp

end MarkovEquilibrium.Revision.ThreeRoots
