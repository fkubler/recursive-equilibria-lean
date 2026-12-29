import MarkovEquilibrium.Revision.BoundaryDifferential

/-!
Appendix C.3, Steps 3c–d. An alternative to hyperbolic functions.
Interpolate the pair (x * c₁^b, x * c₂^b) by a straight line with x = 1
at both ends. In the interior x adjusts to keep total consumption fixed.
The symmetric part of the Jacobian is positive semidefinite by AM–GM.
-/
noncomputable section
open scoped Topology
open Set Filter

namespace MarkovEquilibrium.Revision.Hyperbolic
variable {b e f a d ω x y t : ℝ}

def U (b x a : ℝ) := x * a^b
def V (b e x a : ℝ) := x * (a-e) / a^b
def term (b e a d : ℝ) := (d^b-a^b)*((d-e)/d^b - (a-e)/a^b)

/-- The own-coordinate contribution to the directional derivative. -/
def quad (b e x a u v : ℝ) :=
  (a-e)*u^2 + x*u*v + (x*b*v)^2 * ((e-(1-1/b)*a)/a^2)

theorem quad_deriv {X A : ℝ → ℝ} {u v w : ℝ} (hb : 0 < b)
    (hx : HasDerivAt X u t) (ha : HasDerivAt A v t) (ha0 : 0 < A t)
    (hw : HasDerivAt (fun r => U b (X r) (A r)) w t) (e : ℝ) :
    HasDerivAt (fun r => w * V b e (X r) (A r)) (quad b e (X t) (A t) u v) t := by
  have h := ha.rpow_const (p := b) (Or.inl ha0.ne')
  have hh := (hx.mul h).unique hw
  have hap := Real.rpow_pos_of_pos ha0 b
  have hd := ((hx.mul (ha.sub_const e)).div h hap.ne').const_mul w
  convert hd using 1
  rw [← hh,Real.rpow_sub_one ha0.ne']
  unfold quad
  field_simp [ha0.ne',hap.ne',hb.ne']
  ring

theorem static_amgm (ha : 0 < a) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h : (1-1/b)*(a+d) ≤ 2*Real.sqrt (e*f)) :
    0 ≤ (e-(1-1/b)*a)/a^2 + (f-(1-1/b)*d)/d^2 := by
  have h₁ : 2 * Real.sqrt (e*f) * (a*d) ≤ e*d^2 + f*a^2 := by
    have hs := sq_nonneg (Real.sqrt e * d - Real.sqrt f * a)
    rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt he.le,Real.sq_sqrt hf.le] at hs
    rw [Real.sqrt_mul he.le]
    linarith only [hs]
  have h₂ := mul_le_mul_of_nonneg_right h (mul_pos ha hd).le
  field_simp [ha.ne',hd.ne']
  apply div_nonneg _ (by positivity)
  linarith only [h₁,h₂]

theorem quad_sum (ha : 0 < a) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hl : e+f ≤ a+d) (h : (1-1/b)*(a+d) ≤ 2*Real.sqrt (e*f))
    (x u v : ℝ) : 0 ≤ quad b e x a u v + quad b f x d u (-v) := by
  have h₁ := mul_nonneg (sq_nonneg (x*b*v)) (static_amgm ha hd he hf h)
  have h₂ := mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg u)
  unfold quad
  linarith only [h₁,h₂]

def scale (b ω x y : ℝ) := (x^(b⁻¹)+y^(b⁻¹))/ω
def share (b ω x y : ℝ) := x^(b⁻¹) / scale b ω x y

theorem scale_pos (hω : 0 < ω) (hx : 0 < x) (hy : 0 < y) :
    0 < scale b ω x y := by unfold scale; positivity

theorem share_pos (hω : 0 < ω) (hx : 0 < x) (hy : 0 < y) :
    0 < share b ω x y := div_pos (Real.rpow_pos_of_pos hx _) (scale_pos hω hx hy)

theorem share_sum (_hω : 0 < ω) (hx : 0 < x) (hy : 0 < y) :
    share b ω x y + share b ω y x = ω := by
  unfold share scale
  rw [add_comm (y^(b⁻¹)),← add_div]
  field_simp [show 0 < x^(b⁻¹)+y^(b⁻¹) by positivity]

theorem U_share (hb : 0 < b) (hω : 0 < ω) (hx : 0 < x) (hy : 0 < y) :
    U b ((scale b ω x y)^b) (share b ω x y) = x := by
  have hh : 0 < scale b ω x y := scale_pos hω hx hy
  unfold U share
  rw [Real.div_rpow (Real.rpow_pos_of_pos hx _).le hh.le,
    Real.rpow_inv_rpow hx.le hb.ne', mul_div_cancel₀ _ (Real.rpow_pos_of_pos hh _).ne']

theorem U_complement (hb : 0 < b) (hω : 0 < ω) (hx : 0 < x) (hy : 0 < y) :
    U b ((scale b ω x y)^b) (ω-share b ω x y) = y := by
  have hs : ω-share b ω x y = share b ω y x := by
    linarith only [share_sum (b := b) hω hx hy]
  have heq : scale b ω x y = scale b ω y x := by unfold scale; rw [add_comm]
  rw [hs,heq]
  exact U_share hb hω hy hx

def along (b e f ω u v x y : ℝ) :=
  let X := (scale b ω x y)^b
  let A := share b ω x y
  u * V b e X A + v * V b f X (ω-A)

theorem along_nonneg {x y : ℝ → ℝ} {u v : ℝ} (hb : 0 < b)
    (he : 0 < e) (hf : 0 < f) (hl : e+f ≤ ω)
    (h : (1-1/b)*ω ≤ 2*Real.sqrt (e*f))
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t)
    (hx0 : 0 < x t) (hy0 : 0 < y t) :
    ∃ D : ℝ, HasDerivAt (fun r => along b e f ω u v (x r) (y r)) D t ∧ 0 ≤ D := by
  have hω : 0 < ω := (add_pos he hf).trans_le hl
  let S := fun r => scale b ω (x r) (y r)
  let X := fun r => (S r)^b
  let A := fun r => share b ω (x r) (y r)
  have hs : 0 < S t := scale_pos hω hx0 hy0
  have h₁ := hx.rpow_const (p := b⁻¹) (Or.inl hx0.ne')
  have h₂ := hy.rpow_const (p := b⁻¹) (Or.inl hy0.ne')
  have hS : DifferentiableAt ℝ S t := ((h₁.add h₂).div_const ω).differentiableAt
  have hX : HasDerivAt X (deriv X t) t :=
    (hS.rpow_const (p := b) (Or.inl hs.ne')).hasDerivAt
  have hA : HasDerivAt A (deriv A t) t :=
    (h₁.div hS.hasDerivAt hs.ne').differentiableAt.hasDerivAt
  have hU : HasDerivAt (fun r => U b (X r) (A r)) u t := by
    apply hx.congr_of_eventuallyEq
    filter_upwards [hx.continuousAt.eventually (lt_mem_nhds hx0),
      hy.continuousAt.eventually (lt_mem_nhds hy0)] with r hr hr'
    exact U_share hb hω hr hr'
  have hV : HasDerivAt (fun r => U b (X r) (ω-A r)) v t := by
    apply hy.congr_of_eventuallyEq
    filter_upwards [hx.continuousAt.eventually (lt_mem_nhds hx0),
      hy.continuousAt.eventually (lt_mem_nhds hy0)] with r hr hr'
    exact U_complement hb hω hr hr'
  have ha : 0 < A t := share_pos hω hx0 hy0
  have hd : 0 < ω - A t := by
    have hh : A t + share b ω (y t) (x t) = ω := share_sum hω hx0 hy0
    linarith only [hh,share_pos (b := b) hω hy0 hx0]
  refine ⟨_,(quad_deriv hb hX hA ha hU e).add
    (quad_deriv hb hX (hA.const_sub ω) hd hV f),?_⟩
  apply quad_sum ha hd he hf
  · linarith
  · rwa [add_sub_cancel]

theorem along_endpoint {u v : ℝ} (hb : 0 < b)
    (ha : 0 < a) (hd : 0 < d) (hh : a+d = ω) :
    along b e f ω u v (a^b) (d^b) = u*((a-e)/a^b) + v*((d-f)/d^b) := by
  have hω : 0 < ω := hh ▸ add_pos ha hd
  have hs : scale b ω (a^b) (d^b) = 1 := by
    rw [scale,Real.rpow_rpow_inv ha.le hb.ne',Real.rpow_rpow_inv hd.le hb.ne',hh,div_self hω.ne']
  have heq : ω-a=d := by linarith
  simp only [along,share,hs, Real.one_rpow, Real.rpow_rpow_inv ha.le hb.ne',div_one,heq,V,one_mul]

/-- A non-strict estimate is enough because the price term is strictly
positive for any node where prices differ. -/
theorem static_bound {a' d' : ℝ} (hb : 0 < b)
    (he : 0 < e) (hf : 0 < f) (hl : e+f ≤ ω)
    (h : (1-1/b)*ω ≤ 2*Real.sqrt (e*f))
    (ha : 0 < a) (hd : 0 < d) (ha' : 0 < a') (hd' : 0 < d')
    (h₀ : a+d = ω) (h₁ : a'+d' = ω) :
    0 ≤ term b e a a' + term b f d d' := by
  let u := a'^b - a^b
  let v := d'^b - d^b
  let x := fun t : ℝ => a^b + t*u
  let y := fun t : ℝ => d^b + t*v
  let F := fun t => along b e f ω u v (x t) (y t)
  have hderiv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∃ D, HasDerivAt F D t ∧ 0 ≤ D := by
    have hx : HasDerivAt x u t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const u).const_add (a^b)
    have hy : HasDerivAt y v t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const v).const_add (d^b)
    apply along_nonneg hb he hf hl h hx hy
    · exact CES.affine_positive (fun _ : Unit => a'^b) (fun _ => a^b)
        (fun _ => Real.rpow_pos_of_pos ha' _) (fun _ => Real.rpow_pos_of_pos ha _) ht ()
    · exact CES.affine_positive (fun _ : Unit => d'^b) (fun _ => d^b)
        (fun _ => Real.rpow_pos_of_pos hd' _) (fun _ => Real.rpow_pos_of_pos hd _) ht ()
  have hm : MonotoneOn F (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro t ht
      obtain ⟨D,hD,_⟩ := hderiv t ht
      exact hD.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨D,hD,_⟩ := hderiv t (interior_subset ht)
      exact hD.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨D,hD,hD'⟩ := hderiv t (interior_subset ht)
      exact hD.deriv.symm ▸ hD'
  have hh := hm (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp)
    (show (1:ℝ) ∈ Icc (0:ℝ) 1 by simp) zero_le_one
  have hx : x 1 = a'^b := by unfold x u; ring
  have hy : y 1 = d'^b := by unfold y v; ring
  unfold F at hh
  rw [hx,hy,show x 0 = a^b by simp [x], show y 0 = d^b by simp [y],
    along_endpoint hb ha hd h₀,along_endpoint hb ha' hd' h₁] at hh
  change 0 ≤ u*((a'-e)/a'^b - (a-e)/a^b) + v*((d'-f)/d'^b - (d-f)/d^b)
  linarith only [hh]

end MarkovEquilibrium.Revision.Hyperbolic
