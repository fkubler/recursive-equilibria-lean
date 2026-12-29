import MarkovEquilibrium.Revision.TwoDatesRoots

/-! The two-date example on p. 7. Normalize the price of the second good to 1.
Write t for the positive fourth root of the first price and r for the fourth
root of relative taste. Maximizing utility at curvature four is equivalent
to minimizing cost below. Zero consumption gives utility minus infinity. -/
noncomputable section
namespace MarkovEquilibrium.Revision.TwoDates
open Real
set_option maxHeartbeats 1200000

def cost (r x y : ℝ) := r^4 / x^3 + 1 / y^3
def feasible (t w x y : ℝ) :=
  0 < x ∧ 1/100 ≤ y ∧ t^4*x+y ≤ w
def Opt (t r w x y : ℝ) :=
  feasible t w x y ∧ ∀ a b, feasible t w a b → cost r x y ≤ cost r a b
def Kkt (t r w x y : ℝ) :=
  0 < x ∧ 1/100 ≤ y ∧ t^4*x+y = w ∧ t*x ≤ r*y ∧ (1/100 < y → t*x = r*y)

variable {t r w x y a b : ℝ}

lemma gap (ha : 0 < a) (hx : 0 < x) :
    1/a^3 - 1/x^3 + 3*(a-x)/x^4 = (a-x)^2*(3*a^2+2*a*x+x^2)/(a^3*x^4) := by
  field_simp
  ring

lemma strict (ht : 0 < t) (hr : 0 < r) (h : Kkt t r w x y)
    (k : feasible t w a b) (hne : ¬ (a = x ∧ b = y)) : cost r x y < cost r a b := by
  obtain ⟨hx,hy,hw,hxy,he⟩ := h
  obtain ⟨ha,hb,hW⟩ := k
  have hy' : 0 < y := by linarith
  have hb' : 0 < b := by linarith
  have lin : r^4 * (3*(a-x)/x^4) + 3*(b-y)/y^4 ≤ 0 := by
    have m : (t*x)^4*(b-y) ≤ (r*y)^4*(b-y) := by
      by_cases hh : 1/100 < y
      · rw [he hh]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos ht hx).le hxy 4) (by linarith)
    have p := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (r*y)^4 by positivity)
      (show t^4*(a-x)+(b-y) ≤ 0 by linarith)
    field_simp
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply nonpos_of_mul_nonpos_right _ (pow_pos ht 4)
    linarith only [p,m]
  have sep : 0 < r^4 * ((a-x)^2*(3*a^2+2*a*x+x^2)/(a^3*x^4)) +
      (b-y)^2*(3*b^2+2*b*y+y^2)/(b^3*y^4) := by
    by_cases e : a = x
    · have eq := sub_ne_zero.mpr (show b ≠ y from fun f => hne ⟨e,f⟩)
      positivity
    · have eq := sub_ne_zero.mpr e
      positivity
  rw [← gap ha hx,← gap hb' hy'] at sep
  unfold cost
  simp only [div_eq_mul_inv] at lin sep ⊢
  linarith only [sep,lin]

lemma opt_iff (ht : 0 < t) (hr : 0 < r) (hw : (t^4+1)/100 ≤ w) :
    Opt t r w x y ↔ Kkt t r w x y := by
  have good {u v : ℝ} (h : Kkt t r w u v) : feasible t w u v :=
    ⟨h.1,h.2.1,h.2.2.1.le⟩
  constructor
  · intro h
    let d := r*t^3+1
    have hd : 1 < d := by unfold d; simp; positivity
    have hd' : 0 < d := by linarith
    have hw' : 1/100 < w := by linarith [pow_pos ht 4]
    let v := max (1/100) (w/d)
    let u := (w-v)/t^4
    have hl : v < w := max_lt hw' ((div_lt_iff₀ hd').mpr (by nlinarith))
    have he : t^4*u+v = w := by unfold u; field_simp
    have hv : Kkt t r w u v := by
      refine ⟨div_pos (by linarith) (pow_pos ht _),le_max_left _ _,he,?_,?_⟩
      · have hm : w/d ≤ v := le_max_right _ _
        apply le_of_mul_le_mul_left _ (pow_pos ht 3)
        have hp := (div_le_iff₀ hd').mp hm
        dsimp only [d] at hp
        linarith
      intro hp
      have hm : v = w/d := max_eq_right (le_of_not_gt (fun hh => hp.ne (max_eq_left hh.le).symm))
      have hm' := (eq_div_iff hd'.ne').mp hm
      dsimp only [d] at hm'
      apply mul_left_cancel₀ (pow_pos ht 3).ne'
      linarith
    have : x = u ∧ y = v := by
      apply Classical.byContradiction
      intro bad
      exact not_le.mpr (strict ht hr hv h.1 bad) (h.2 u v (good hv))
    rwa [this.1,this.2]
  · intro h
    refine ⟨good h, fun a b k => ?_⟩
    by_cases e : a = x ∧ b = y
    · rw [e.1,e.2]
    exact (strict ht hr h k e).le

def R := Real.sqrt 10
lemma rp : 0 < R := Real.sqrt_pos.2 (by norm_num)
lemma rs : R^2 = 10 := Real.sq_sqrt (by norm_num)
lemma rangeR : 31/10 < R ∧ R < 32/10 := by
  constructor <;> nlinarith [rp,rs]

/-- The first household owns 0.99 and 0.01, the second 0.01 and 0.99.
The final two consumption coordinates are determined by market clearing. -/
def CE (t x y : ℝ) : Prop :=
  0 < t ∧ Opt t R ((99*t^4+1)/100) x y ∧
    Opt t R⁻¹ ((t^4+99)/100) (1-x) (1-y)

lemma ce_iff (ht : 0 < t) :
    CE t x y ↔ Kkt t R ((99*t^4+1)/100) x y ∧
      Kkt t R⁻¹ ((t^4+99)/100) (1-x) (1-y) := by
  rw [CE,and_iff_right ht,opt_iff ht rp (by linarith [pow_pos ht 4]),
    opt_iff ht (inv_pos.mpr rp) (by linarith)]

lemma interior (h : CE t x y) :
    t^4*x + y = (99*t^4+1)/100 ∧ t*x = R*y ∧ R*t*(1-x) = 1-y := by
  have ht := h.1
  obtain ⟨⟨_,hy,hw,h₁,he⟩,_,hz,_,h₂,hf⟩ := (ce_iff ht).mp h
  rw [le_inv_mul_iff₀ rp,← mul_assoc] at h₂
  refine ⟨hw,he ?_,?_⟩
  · apply lt_of_not_ge
    intro hh
    have cy : y = 1/100 := by linarith
    have cx : x = 99/100 := by
      apply mul_left_cancel₀ (pow_pos ht 4).ne'
      linarith
    have e := hf (by linarith)
    rw [eq_inv_mul_iff_mul_eq₀ rp.ne',cx,cy] at e
    rw [cx,cy] at h₁
    nlinarith [rangeR.2, mul_lt_mul_of_pos_right rangeR.2 ht]
  have hl : 1/100 < 1-y := by
    apply lt_of_not_ge
    intro hh
    have cy : y = 99/100 := by linarith
    have hj := he (by linarith)
    have hp : 0 < t*(1-x) := mul_pos ht ((ce_iff ht).mp h).2.1
    have tb : 3 < t := by nlinarith [rangeR.1]
    have xu : x ≤ 99/100 := by
      apply le_of_mul_le_mul_left _ (pow_pos ht 4)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left xu ht.le, mul_lt_mul_of_pos_right rangeR.1 hp]
  have e := hf hl
  rwa [eq_inv_mul_iff_mul_eq₀ rp.ne',← mul_assoc] at e

def X (t : ℝ) := (10*t-R)/(9*t)
def Y (t : ℝ) := (R*t-1)/9
def residual (t : ℝ) := (t^2-1)*(109*(t^2+1)-100*R*t)

lemma budget (ht : 0 < t) :
    t^4*X t + Y t - (99*t^4+1)/100 = residual t/900 := by
  unfold X Y residual
  field_simp
  ring

lemma characterize (h : CE t x y) : residual t = 0 ∧ x = X t ∧ y = Y t := by
  obtain ⟨hw,hx,he⟩ := interior h
  have ht := h.1
  have hx' : x = X t := by
    unfold X
    apply (eq_div_iff (by positivity : 9*t ≠ 0)).mpr
    linear_combination -hx - R * he + (t-t*x)*rs
  have hy' : y = Y t := by
    unfold Y
    linear_combination -(R/9)*hx - (1/9)*he - (y/9)*rs
  rw [hx',hy'] at hw
  exact ⟨by linarith [budget ht],hx',hy'⟩

lemma realize (hl : 39/100 < t) (hu : t < 251/100) (hz : residual t = 0) :
    CE t (X t) (Y t) := by
  have ht : 0 < t := by linarith
  have hw : t^4*X t + Y t = (99*t^4+1)/100 := by linarith [budget ht]
  have hx : 0 < X t := div_pos (by linarith [rangeR.2]) (by positivity)
  have hx' : X t < 1 := (div_lt_iff₀ (by positivity : 0 < 9*t)).mpr (by linarith [rangeR.1])
  have hy : 1/100 < Y t := by unfold Y; nlinarith [rangeR.1]
  have hy' : 1/100 < 1-Y t := by unfold Y; nlinarith [rangeR.2]
  have he : t*X t = R*Y t := by
    unfold X Y
    field_simp
    nlinarith [congrArg (fun a => a*t) rs]
  have hf : t*(1-X t) = R⁻¹*(1-Y t) := by
    rw [eq_inv_mul_iff_mul_eq₀ rp.ne']
    unfold X Y
    field_simp
    nlinarith [rs]
  exact (ce_iff ht).mpr ⟨⟨hx,hy.le,hw,he.le,fun _ => he⟩,
    sub_pos.mpr hx',hy'.le,by linarith,hf.le,fun _ => hf⟩

/-- Exactly three equilibria up to price normalization. The other household
consumes (1-x,1-y). Distinct positive t give distinct relative prices t^4. -/
theorem three_equilibria :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧
      ∀ t x y, CE t x y ↔ (t = a ∨ t = 1 ∨ t = b) ∧ x = X t ∧ y = Y t := by
  obtain ⟨a,b,al,ah,bl,bh,h⟩ := roots
  refine ⟨a,b,by linarith,ah,bl,?_⟩
  intro t x y
  constructor
  · intro hc
    obtain ⟨hz,hx,hy⟩ := characterize hc
    exact ⟨(h t hc.1).mp hz,hx,hy⟩
  rintro ⟨ht,rfl,rfl⟩
  have hl : 39/100 < t := by rcases ht with rfl | rfl | rfl <;> linarith
  have hu : t < 251/100 := by rcases ht with rfl | rfl | rfl <;> linarith
  exact realize hl hu ((h t (by linarith)).mpr ht)

end MarkovEquilibrium.Revision.TwoDates
