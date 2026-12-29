import Mathlib

/-!
## Appendix B.4, Steps 1–3

Write t = 1/Ω. Multiplying F(y) − K by (1 + y^(γ−1))(1 − tψ(y))
gives the residual below. Choosing the middle root explicitly and using
Rolle's theorem twice yields exactly three positive, simple roots.
-/
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots
open Real Filter Set
open scoped Topology

def φ (γ y : ℝ) := y^(γ-1) / (1+y^(γ-1))
def ψ (γ y : ℝ) := y * φ γ y
def F (γ d t y : ℝ) := y * (1+d-φ γ y) / (1-t*ψ γ y)
def residual (γ d t K y : ℝ) :=
  (1+d)*y-K + (d+K*t)*y^γ - K*y^(γ-1)
def first (γ d t K y : ℝ) :=
  (1+d) + (d+K*t)*γ*y^(γ-1) - K*(γ-1)*y^(γ-2)
def second (γ d t K y : ℝ) :=
  (γ-1)*y^(γ-3)*((d+K*t)*γ*y-K*(γ-2))

variable {γ d t K c : ℝ}

lemma mul_power (a : ℝ) (hy : 0 < c) : c * c^(a-1) = c^a := by
  rw [mul_comm,← Real.rpow_add_one hy.ne',sub_add_cancel]

lemma form (hy : 0 < c) : residual γ d t K c =
    c*(1+d+d*c^(γ-1)) - K*(1+c^(γ-1)-t*c*c^(γ-1)) := by
  rw [residual,← mul_power γ hy]
  ring

lemma equation (hd : 0 < d) (hk : 0 < K) (hc : 0 < c) :
    residual γ d t K c = 0 ↔ t * ψ γ c < 1 ∧ F γ d t c = K := by
  have hu := Real.rpow_pos_of_pos hc (γ-1)
  have hn : 0 < 1+c^(γ-1) := by positivity
  have hp : 0 < c*(1+d+d*c^(γ-1)) := by positivity
  have e : (1-t*ψ γ c) * (1+c^(γ-1)) = 1+c^(γ-1)-t*c*c^(γ-1) := by
    rw [ψ,φ]
    field_simp
    <;> ring
  have e' : c*(1+d-φ γ c) * (1+c^(γ-1)) = c*(1+d+d*c^(γ-1)) := by
    rw [φ]
    field_simp
    <;> ring_nf <;> simp
  rw [form hc, ← e, ← e',← mul_assoc K,← sub_mul,mul_eq_zero,
    or_iff_left hn.ne', sub_eq_zero]
  constructor
  · intro h
    have h₁ := pos_of_mul_pos_left (hp.trans_eq e'.symm) hn.le
    rw [h] at h₁
    have hh := pos_of_mul_pos_right h₁ hk.le
    exact ⟨sub_pos.mp hh,(div_eq_iff hh.ne').mpr h⟩
  · exact fun h => (div_eq_iff (sub_pos.mpr h.1).ne').mp h.2

lemma derivative (γ d t K : ℝ) (hc : 0 < c) :
    HasDerivAt (residual γ d t K) (first γ d t K c) c := by
  have a := (hasDerivAt_id' c).rpow_const (p := γ) (Or.inl hc.ne')
  have b := (hasDerivAt_id' c).rpow_const (p := γ-1) (Or.inl hc.ne')
  convert (((((hasDerivAt_id' c).const_mul (1+d)).sub_const K).add
    (a.const_mul (d+K*t))).sub (b.const_mul K)) using 1
  all_goals simp only [first,show γ-1-1 = γ-2 by ring]; ring

lemma derivative₂ (γ d t K : ℝ) (hc : 0 < c) :
    HasDerivAt (first γ d t K) (second γ d t K c) c := by
  have a := (hasDerivAt_id' c).rpow_const (p := γ-1) (Or.inl hc.ne')
  have b := (hasDerivAt_id' c).rpow_const (p := γ-2) (Or.inl hc.ne')
  have he : c^(γ-2) = c*c^(γ-3) := by
    simpa only [show γ-2-1 = γ-3 by ring] using (mul_power (γ-2) hc).symm
  convert (((a.const_mul ((d+K*t)*γ)).const_add (1+d)).sub (b.const_mul (K*(γ-1)))) using 1
  all_goals simp only [second,show γ-1-1 = γ-2 by ring,show γ-2-1 = γ-3 by ring,he]; ring

lemma no_three_critical (hg : 2 < γ) (hd : 0 < d) (ht : 0 < t) (hk : 0 < K)
    {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (ex : first γ d t K x = 0) (ey : first γ d t K y = 0) (ez : first γ d t K z = 0) :
    False := by
  have step (a b : ℝ) (ha : 0 < a) (hab : a < b)
      (he : first γ d t K a = first γ d t K b) :
      ∃ u ∈ Ioo a b, (d+K*t)*γ*u = K*(γ-2) := by
    obtain ⟨u,hu,he'⟩ := exists_hasDerivAt_eq_zero (f' := second γ d t K) hab
      (fun v hv => (derivative₂ γ d t K (ha.trans_le hv.1)).continuousAt.continuousWithinAt)
      he (fun v hv => derivative₂ γ d t K (ha.trans hv.1))
    have hpos := mul_pos (show 0 < γ-1 by linarith) (Real.rpow_pos_of_pos (ha.trans hu.1) (γ-3))
    exact ⟨u,hu,sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left hpos.ne')⟩
  obtain ⟨u,hu,h1⟩ := step x y hx hxy (ex.trans ey.symm)
  obtain ⟨v,hv,h2⟩ := step y z (hx.trans hxy) hyz (ey.trans ez.symm)
  have hγ : 0 < γ := by linarith
  exact (mul_lt_mul_of_pos_left (hu.2.trans hv.1) (show 0 < (d+K*t)*γ by positivity)).ne
    (h1.trans h2.symm)

lemma critical {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (ea : residual γ d t K a = 0) (eb : residual γ d t K b = 0) :
    ∃ u ∈ Ioo a b, first γ d t K u = 0 :=
  exists_hasDerivAt_eq_zero hab
    (fun v hv => (derivative γ d t K (ha.trans_le hv.1)).continuousAt.continuousWithinAt)
    (ea.trans eb.symm) (fun v hv => derivative γ d t K (ha.trans hv.1))

lemma no_four (hg : 2 < γ) (hd : 0 < d) (ht : 0 < t) (hk : 0 < K)
    {a b e f : ℝ} (ha : 0 < a) (hab : a < b) (hbe : b < e) (hef : e < f)
    (ea : residual γ d t K a = 0) (eb : residual γ d t K b = 0)
    (ee : residual γ d t K e = 0) (ef : residual γ d t K f = 0) : False := by
  obtain ⟨x,hx,hx'⟩ := critical ha hab ea eb
  obtain ⟨y,hy,hy'⟩ := critical (ha.trans hab) hbe eb ee
  obtain ⟨z,hz,hz'⟩ := critical ((ha.trans hab).trans hbe) hef ee ef
  exact no_three_critical hg hd ht hk (ha.trans hx.1) (hx.2.trans hy.1)
    (hy.2.trans hz.1) hx' hy' hz'


lemma bracket (hg : 2 < γ) (hd : 0 < d) (ht : 0 < t) (hk : 0 < K)
    (hc : 0 < c) (he : residual γ d t K c = 0) (hn : first γ d t K c < 0) :
    ∃ a b, 0 < a ∧ a < c ∧ c < b ∧ residual γ d t K a = 0 ∧ residual γ d t K b = 0 := by
  let r := residual γ d t K
  have hc' : Continuous r := by
    have h₁ : 0 ≤ γ := by linarith
    have h₂ : 0 ≤ γ-1 := by linarith
    unfold r residual
    fun_prop (disch := first | exact Or.inr h₁ | exact Or.inr h₂ | positivity)
  have h0 : r 0 < 0 := by
    simp only [r,residual,Real.zero_rpow (by linarith : γ ≠ 0),
      Real.zero_rpow (by linarith : γ-1 ≠ 0)]
    linarith
  let u := c + K/d + 1
  have hcu : c < u := by unfold u; linarith [div_pos hk hd]
  have hp : 0 < r u := by
    have hu := hc.trans hcu
    have huw := Real.rpow_pos_of_pos hu (γ-1)
    have hdu : K < u*d := (div_lt_iff₀ hd).mp (by unfold u; linarith)
    rw [show r = residual γ d t K from rfl,form hu]
    nlinarith only [hdu,hu,mul_pos (sub_pos.mpr hdu) huw,
      mul_pos (mul_pos hk ht) (mul_pos hu huw)]
  have hneg : ∀ᶠ x in 𝓝[≠] c, slope r c x < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp (derivative γ d t K hc)).eventually (gt_mem_nhds hn)
  obtain ⟨x,hx,hcx,sx⟩ := ((show ∀ᶠ x in 𝓝[<] c, 0 < x from
    (lt_mem_nhds hc).filter_mono nhdsWithin_le_nhds).and
      ((show ∀ᶠ x in 𝓝[<] c, x < c from self_mem_nhdsWithin).and (hneg.filter_mono (nhdsLT_le_nhdsNE c)))).exists
  obtain ⟨y,hy,hcy,sy⟩ := ((show ∀ᶠ y in 𝓝[>] c, y < u from
    (gt_mem_nhds hcu).filter_mono nhdsWithin_le_nhds).and
      ((show ∀ᶠ y in 𝓝[>] c, c < y from self_mem_nhdsWithin).and (hneg.filter_mono (nhdsGT_le_nhdsNE c)))).exists
  change x < c at hcx
  change c < y at hcy
  have ec : r c = 0 := he
  rw [slope_def_field,ec,sub_zero,div_lt_iff_of_neg (sub_neg.mpr hcx),zero_mul] at sx
  rw [slope_def_field,ec,sub_zero,div_lt_iff₀ (sub_pos.mpr hcy),zero_mul] at sy
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc hx.le hc'.continuousOn (show (0:ℝ) ∈
    Icc (r 0) (r x) from ⟨h0.le,sx.le⟩)
  obtain ⟨b,hb,eb⟩ := intermediate_value_Icc hy.le hc'.continuousOn (show (0:ℝ) ∈
    Icc (r y) (r u) from ⟨sy.le,hp.le⟩)
  exact ⟨a,b,lt_of_le_of_ne ha.1 (fun h => h0.ne (h.symm ▸ ea)),ha.2.trans_lt hcx,
    hcy.trans_le hb.1,ea,eb⟩

def limitD (γ : ℝ) := (γ-2)^2/(4*(γ-1))

lemma limit_share (hg : 2 < γ) :
    limitD γ / (1+limitD γ) = (1-2/γ)^2 := by
  have hp : 0 < γ := by linarith
  have h1 : 0 < γ-1 := by linarith
  have h2 : 0 < γ-2 := by linarith
  unfold limitD
  field_simp
  <;> ring

lemma middle (hg : 2 < γ) (hd : 0 < d) (hsmall : d < limitD γ) :
    ∃ t K c, 0 < t ∧ 0 < K ∧ 0 < c ∧
      residual γ d t K c = 0 ∧ first γ d t K c < 0 := by
  have hp : 0 < γ := by linarith
  have h1 : 0 < γ-1 := by linarith
  have h2 : 0 < γ-2 := by linarith
  let u := γ/(γ-2)
  have hu : 0 < u := div_pos hp h2
  let x := u ^ (γ-1)⁻¹
  have hx : 0 < x := Real.rpow_pos_of_pos hu _
  have hx1 : x^(γ-1) = u := by
    unfold x
    rw [← Real.rpow_mul hu.le, inv_mul_cancel₀ h1.ne', Real.rpow_one]
  have hx2 : x^(γ-2) = u/x := by
    rw [eq_div_iff hx.ne',mul_comm,← hx1]
    simpa only [show γ-1-1 = γ-2 by ring] using mul_power (γ-1) hx
  have e : limitD γ * (1+u)^2 + 1 - (γ-2)*u = 0 := by
    unfold limitD u
    field_simp
    <;> ring
  let k (v : ℝ) := x*(1+d+d*u)/(1+u-v*x*u)
  have hder : first γ d 0 (k 0) x < 0 := by
    have eq : first γ d 0 (k 0) x * (1+u) = d*(1+u)^2 + 1 - (γ-2)*u := by
      rw [first,hx1,hx2]
      simp only [k,zero_mul,sub_zero,mul_zero,add_zero]
      field_simp
      <;> ring
    apply neg_of_mul_neg_left _ (by positivity : 0 ≤ 1+u)
    rw [eq]
    linarith only [e,mul_lt_mul_of_pos_right hsmall (show 0 < (1+u)^2 by positivity)]
  have hk : ContinuousAt k 0 := by
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    simp only [zero_mul,sub_zero]
    positivity
  have hdk : ContinuousAt (fun v => first γ d v (k v) x) 0 := by
    unfold first
    fun_prop
  have hdv : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1+u-v*x*u := by
    have hc : Continuous (fun v : ℝ => 1+u-v*x*u) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simp; linarith))
  obtain ⟨v,hv,hvd,hvn⟩ := ((show ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v from self_mem_nhdsWithin).and
    ((hdv.and (hdk.eventually (gt_mem_nhds hder))).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨v,k v,x,hv,div_pos (by positivity) hvd,hx,?_,hvn⟩
  rw [form hx,hx1]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hvd.ne').symm


/-- For every strictly smaller share, the scalar market has exactly
three feasible solutions. Each is a simple zero of the cleared residual. -/
theorem three_roots (γ ι : ℝ) (hg : 2 < γ) (hι : ι < (1-2/γ)^2) :
    ∃ d t K a c b : ℝ, 0 < d ∧ ι < d/(1+d) ∧ 0 < t ∧ 0 < K ∧
      0 < a ∧ a < c ∧ c < b ∧
      (∀ x, 0 < x → (t*ψ γ x < 1 ∧ F γ d t x = K ↔ x = a ∨ x = c ∨ x = b)) ∧
      (∀ x, 0 < x → residual γ d t K x = 0 → first γ d t K x ≠ 0) := by
  have hd0 : 0 < limitD γ := by
    have h₁ : 0 < γ-2 := by linarith
    have h₂ : 0 < γ-1 := by linarith
    unfold limitD
    positivity
  have hcf : ContinuousAt (fun x : ℝ => x/(1+x)) (limitD γ) := by
    fun_prop (disch := positivity)
  rw [← limit_share hg] at hι
  have h1 : ∀ᶠ x in 𝓝 (limitD γ), 0 < x ∧ ι < x/(1+x) :=
    (eventually_gt_nhds hd0).and (hcf.eventually (lt_mem_nhds hι))
  obtain ⟨d,hd',hd,hid⟩ := ((show ∀ᶠ x in 𝓝[<] (limitD γ), x < limitD γ from self_mem_nhdsWithin).and
    (h1.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨t,K,c,ht,hk,hc,ec,hneg⟩ := middle hg hd hd'
  obtain ⟨a,b,ha,hac,hcb,ea,eb⟩ := bracket hg hd ht hk hc ec hneg
  have roots (x : ℝ) (hx : 0 < x) : residual γ d t K x = 0 ↔ x = a ∨ x = c ∨ x = b := by
    constructor
    · intro ex
      rcases lt_trichotomy x a with h|h|h
      · exact (no_four hg hd ht hk hx h hac hcb ex ea ec eb).elim
      · exact .inl h
      rcases lt_trichotomy x c with j|j|j
      · exact (no_four hg hd ht hk ha h j hcb ea ex ec eb).elim
      · exact .inr (.inl j)
      rcases lt_trichotomy x b with k|k|k
      · exact (no_four hg hd ht hk ha hac j k ea ec ex eb).elim
      · exact .inr (.inr k)
      · exact (no_four hg hd ht hk ha hac hcb k ea ec eb ex).elim
    · rintro (rfl|rfl|rfl) <;> assumption
  refine ⟨d,t,K,a,c,b,hd,hid,ht,hk,ha,hac,hcb,fun x hx =>
    (equation hd hk hx).symm.trans (roots x hx),?_⟩
  obtain ⟨u,hu,eu⟩ := critical ha hac ea ec
  obtain ⟨v,hv,ev⟩ := critical hc hcb ec eb
  intro x hx ex
  rcases (roots x hx).mp ex with rfl|rfl|rfl
  · exact fun e => no_three_critical hg hd ht hk ha hu.1 (hu.2.trans hv.1) e eu ev
  · exact hneg.ne
  · exact fun e => no_three_critical hg hd ht hk (ha.trans hu.1) (hu.2.trans hv.1) hv.2 eu ev e

end MarkovEquilibrium.Revision.ThreeRoots
