import Mathlib

/-!
Section 5, static sharing and the test (25).

Use a = 1/γ₁ and b = 1/γ₂. We express the common lower/upper bound
condition over all pairs of states. On a finite nonempty state set this
is the max/min test (25). The proof of sharpness uses log u ≤ u - 1
and an exact square identity in place of differentiating a log spread.
-/

noncomputable section
namespace MarkovEquilibrium.TwoCriterion
open Set Real
variable {S : Type*} {a b z w : ℝ}

/-- Equation (25), using all pairs instead of extrema. -/
def Eligible (a b : ℝ) (χ : S → ℝ → ℝ) : Prop :=
  ∀ (k : ℝ) (s t : S), max 0 ((1-a)*χ s k) ≤ min 1 (b+(1-b)*χ t k)

/-- The denominator of the inverse share map on page 14. -/
def den (a b z : ℝ) := b*(1-z)+a*z
def left (a b z : ℝ) := b*(1-z)/den a b z
def right (a b z : ℝ) := a*z/den a b z
def F (a b z : ℝ) := log (left a b z)/a - log (right a b z)/b

/-- The log form of (23) using τ from (31) and χ in place of the share. -/
def Static (a b : ℝ) (τ : S → ℝ) (χ : S → ℝ → ℝ) : Prop :=
  ∀ s k, χ s k ∈ Ioo (0:ℝ) 1 ∧ F a b (χ s k) = k - log (τ s)

/-- The right hand side of (33). -/
def threshold (a b : ℝ) :=
  ((1-b)/(1-a)) ^ (1/a-1/b) * (1-a-b) ^ (-(1/a+1/b))

lemma den_pos (ha : 0 < a) (hb : 0 < b) (hz : z ∈ Ioo (0:ℝ) 1) :
    0 < den a b z :=
  add_pos (mul_pos hb (sub_pos.mpr hz.2)) (mul_pos ha hz.1)

lemma left_pos (ha : 0 < a) (hb : 0 < b) (hz : z ∈ Ioo (0:ℝ) 1) :
    0 < left a b z := div_pos (mul_pos hb (sub_pos.mpr hz.2)) (den_pos ha hb hz)

lemma right_pos (ha : 0 < a) (hb : 0 < b) (hz : z ∈ Ioo (0:ℝ) 1) :
    0 < right a b z := div_pos (mul_pos ha hz.1) (den_pos ha hb hz)

theorem strictAnti_F (ha : 0 < a) (hb : 0 < b) :
    StrictAntiOn (F a b) (Ioo (0:ℝ) 1) := by
  intro z hz w hw hzw
  have h : 0 < a*b*(w-z) := mul_pos (mul_pos ha hb) (sub_pos.mpr hzw)
  have h₁ : left a b w < left a b z := by
    apply (div_lt_div_iff₀ (den_pos ha hb hw) (den_pos ha hb hz)).2
    unfold den
    linarith only [h]
  have h₂ : right a b z < right a b w := by
    apply (div_lt_div_iff₀ (den_pos ha hb hz) (den_pos ha hb hw)).2
    unfold den
    linarith only [h]
  exact sub_lt_sub (div_lt_div_of_pos_right (log_lt_log (left_pos ha hb hw) h₁) ha)
    (div_lt_div_of_pos_right (log_lt_log (right_pos ha hb hz) h₂) hb)

/-- Recover the original shares x and 1-x from χ. -/
theorem share_recovery (ha : 0 < a) (hb : 0 < b) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    let z := b*(1-x)/(b*(1-x)+a*x)
    z ∈ Ioo (0:ℝ) 1 ∧ left a b z = x ∧ right a b z = 1-x := by
  let z := b*(1-x)/(b*(1-x)+a*x)
  have h1 := mul_pos hb (sub_pos.mpr hx.2)
  have h2 := mul_pos ha hx.1
  have hs := add_pos h1 h2
  have hz : z ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos h1 hs, (div_lt_one hs).2 (by linarith)⟩
  refine ⟨hz, (div_eq_iff (den_pos ha hb hz).ne').2 ?_, (div_eq_iff (den_pos ha hb hz).ne').2 ?_⟩
  all_goals
    dsimp [den, z]
    field_simp
    ring

/-- Existence of the static share at arbitrary log relative wealth and positive tastes. -/
theorem exists_static_point (ha : 0 < a) (hb : 0 < b) (k : ℝ) :
    ∃! z ∈ Ioo (0:ℝ) 1, F a b z = k := by
  let f := fun x : ℝ => x ^ (1/a) - exp k * (1-x) ^ (1/b)
  have hA := one_div_pos.mpr ha
  have hB := one_div_pos.mpr hb
  have hf : Continuous f := by
    unfold f
    exact (continuous_id'.rpow_const (fun _ => Or.inr hA.le)).sub
      (continuous_const.mul ((continuous_const.sub continuous_id').rpow_const (fun _ => Or.inr hB.le)))
  have h0 : f 0 < 0 := by simp [f, Real.zero_rpow (inv_ne_zero ha.ne'), Real.exp_pos]
  have h1 : 0 < f 1 := by simp [f, Real.zero_rpow (inv_ne_zero hb.ne')]
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo zero_le_one hf.continuousOn
    (show (0:ℝ) ∈ Ioo (f 0) (f 1) from ⟨h0, h1⟩)
  have eq : x ^ (1/a) = exp k * (1-x) ^ (1/b) := sub_eq_zero.mp hfx
  have hlog := congrArg Real.log eq
  rw [log_rpow hx.1, log_mul (exp_pos _).ne'
    (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _).ne', log_exp, log_rpow (sub_pos.mpr hx.2)] at hlog
  obtain ⟨hz,hL,hR⟩ := share_recovery ha hb hx
  have hzF : F a b (b*(1-x)/(b*(1-x)+a*x)) = k := by
    rw [F, hL, hR]
    simp only [one_div, div_eq_mul_inv, mul_comm (a⁻¹), mul_comm (b⁻¹)] at hlog ⊢
    linarith only [hlog]
  refine ⟨_, ⟨hz, hzF⟩, ?_⟩
  rintro y ⟨hy,hyF⟩
  exact (strictAnti_F ha hb).injOn hy hz (hyF.trans hzF.symm)

theorem static_exists_unique (ha : 0 < a) (hb : 0 < b) (τ : S → ℝ) :
    ∃! χ, Static a b τ χ := by
  have h : ∀ (s : S) (k : ℝ), ∃ z, z ∈ Ioo (0:ℝ) 1 ∧ F a b z = k - log (τ s) :=
    fun s k => (exists_static_point ha hb _).exists
  choose χ hχ using h
  refine ⟨χ, hχ, ?_⟩
  intro ξ hξ
  funext s k
  exact (strictAnti_F ha hb).injOn (hξ s k).1 (hχ s k).1
    ((hξ s k).2.trans (hχ s k).2.symm)

lemma lower_le (ha : 0 < a) (hz : z ∈ Ioo (0:ℝ) 1) : (1-a)*z ≤ z := by
  nlinarith [hz.1]
lemma le_upper (hb : 0 < b) (hz : z ∈ Ioo (0:ℝ) 1) : z ≤ b+(1-b)*z := by
  nlinarith [hz.2]

lemma eligible_of_pairs {τ : S → ℝ} {χ : S → ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : Static a b τ χ)
    (hp : ∀ (k : ℝ) (s t : S), (1-a)*χ s k ≤ b+(1-b)*χ t k) :
    Eligible a b χ := by
  intro k s t
  exact max_le (le_min zero_le_one ((h t k).1.1.le.trans (le_upper hb (h t k).1)))
    (le_min ((lower_le ha (h s k).1).trans (h s k).1.2.le) (hp k s t))

/-- Corollary 1(i). -/
theorem eligible_of_sum {τ : S → ℝ} {χ : S → ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : Static a b τ χ) (hab : 1 ≤ a+b) :
    Eligible a b χ := by
  apply eligible_of_pairs ha hb h
  intro k s t
  have H := (h s k).1
  have K := (h t k).1
  by_cases h₁ : 1 ≤ a
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) H.1.le).trans
      (K.1.le.trans (le_upper hb K))
  by_cases h₂ : 1 ≤ b
  · have l := (lower_le ha H).trans H.2.le
    exact l.trans (by nlinarith [K.2])
  exact (mul_le_of_le_one_right (by linarith : 0 ≤ 1-a) H.2.le).trans
    ((show 1-a ≤ b by linarith).trans (le_add_of_nonneg_right
      (mul_nonneg (by linarith) K.1.le)))

/-- Corollary 1(ii). -/
theorem eligible_of_constant {τ : S → ℝ} {χ : S → ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : Static a b τ χ) (hτ : ∀ s t, τ s = τ t) :
    Eligible a b χ := by
  apply eligible_of_pairs ha hb h
  intro k s t
  have heq : χ s k = χ t k := (strictAnti_F ha hb).injOn (h s k).1 (h t k).1
    (by rw [(h s k).2,(h t k).2,hτ s t])
  rw [heq]
  exact (lower_le ha (h t k).1).trans (le_upper hb (h t k).1)

section Spread
def boundary (a b z : ℝ) := (b+(1-b)*z)/(1-a)

lemma threshold_pos (ha : 0 < a) (hb : 0 < b) (hab : a+b < 1) :
    0 < threshold a b := by
  have A : 0 < 1-a := by linarith
  have B : 0 < 1-b := by linarith
  have T : 0 < 1-a-b := by linarith
  unfold threshold
  positivity

/-- Log threshold split into its two consumption-share components. -/
lemma log_threshold (ha : 0 < a) (hb : 0 < b) (hab : a+b < 1) :
    log (threshold a b) =
      log (((1-b)/(1-a))/(1-a-b))/a + log ((((1-b)/(1-a))*(1-a-b))⁻¹)/b := by
  have A : 0 < 1-a := by linarith
  have B : 0 < 1-b := by linarith
  have T : 0 < 1-a-b := by linarith
  have C := div_pos B A
  rw [threshold, log_mul (Real.rpow_pos_of_pos C _).ne' (Real.rpow_pos_of_pos T _).ne',
    log_rpow C, log_rpow T, log_div C.ne' T.ne', Real.log_inv, log_mul C.ne' T.ne']
  ring

lemma log_difference (ha : 0 < a) (hb : 0 < b) (hab : a+b < 1)
    (hz : z ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1) :
    log (threshold a b) - (F a b z - F a b w) =
      log ((((1-b)/(1-a))/(1-a-b)) * (left a b w / left a b z))/a +
      log ((((1-b)/(1-a))*(1-a-b))⁻¹ * (right a b z / right a b w))/b := by
  have A : 0 < 1-a := by linarith
  have B : 0 < 1-b := by linarith
  have T : 0 < 1-a-b := by linarith
  have C := div_pos B A
  rw [log_threshold ha hb hab,
    log_mul (div_pos C T).ne' (div_pos (left_pos ha hb hw) (left_pos ha hb hz)).ne',
    log_mul (inv_pos.mpr (mul_pos C T)).ne' (div_pos (right_pos ha hb hz) (right_pos ha hb hw)).ne',
    log_div (left_pos ha hb hw).ne' (left_pos ha hb hz).ne',
    log_div (right_pos ha hb hz).ne' (right_pos ha hb hw).ne']
  unfold F
  ring

set_option maxHeartbeats 800000 in
lemma factors_on_boundary (ha : 0 < a) (hb : 0 < b) (hab : a+b < 1)
    (hz : z ∈ Ioo (0:ℝ) 1) (hw : w = boundary a b z) :
    (((1-b)/(1-a))/(1-a-b)) * (left a b w / left a b z) =
      (1-a-b-(1-b)*z)/((1-a)*(1-a-b)*(1-z)) ∧
    (((1-b)/(1-a))*(1-a-b))⁻¹ * (right a b z / right a b w) =
      (1-a)*z/((1-a-b)*(b+(1-b)*z)) := by
  have A : 0 < 1-a := by linarith
  have B : 0 < 1-b := by linarith
  have T : 0 < 1-a-b := by linarith
  have Z := sub_pos.mpr hz.2
  have J := add_pos hb (mul_pos B hz.1)
  have D := den_pos ha hb hz
  have Dw : den a b w = (1-b)/(1-a)*den a b z := by
    rw [hw]
    unfold den boundary
    field_simp
    ring
  unfold left right
  rw [Dw, hw]
  unfold boundary
  constructor <;> field_simp <;> ring

set_option maxHeartbeats 800000 in
lemma spread_lower_bound (ha : 0 < a) (hb : 0 < b) (hab : a+b < 1)
    (hz : z ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1) (he : w = boundary a b z) :
    log (threshold a b) ≤ F a b z - F a b w := by
  have A : 0 < 1-a := by linarith
  have B : 0 < 1-b := by linarith
  have T : 0 < 1-a-b := by linarith
  have Z := sub_pos.mpr hz.2
  have J := add_pos hb (mul_pos B hz.1)
  have C := div_pos B A
  apply sub_nonpos.mp
  rw [log_difference ha hb hab hz hw]
  have H := div_le_div_of_nonneg_right (log_le_sub_one_of_pos
    (mul_pos (div_pos C T) (div_pos (left_pos ha hb hw) (left_pos ha hb hz)))) ha.le
  have K := div_le_div_of_nonneg_right (log_le_sub_one_of_pos
    (mul_pos (inv_pos.mpr (mul_pos C T)) (div_pos (right_pos ha hb hz) (right_pos ha hb hw)))) hb.le
  apply (add_le_add H K).trans
  obtain ⟨hu, hv⟩ := factors_on_boundary ha hb hab hz he
  rw [hu, hv]
  have hsq : 0 ≤ (1-a-b-(2-a-b)*z)^2/((1-a)*(1-z)*(1-a-b)*(b+(1-b)*z)) := by
    positivity
  apply le_trans _ (neg_nonpos.mpr hsq)
  apply le_of_eq
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma spread_attained (ha : 0 < a) (hb : 0 < b) (hab : a+b < 1) :
    ∃ z w, z ∈ Ioo (0:ℝ) 1 ∧ w ∈ Ioo (0:ℝ) 1 ∧ w = boundary a b z ∧
      log (threshold a b) = F a b z - F a b w := by
  have A : 0 < 1-a := by linarith
  have B : 0 < 1-b := by linarith
  have T : 0 < 1-a-b := by linarith
  have D : 0 < 1+(1-a-b) := by linarith
  let z := (1-a-b)/(1+(1-a-b))
  let w := 1/(1+(1-a-b))
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨div_pos T D, (div_lt_one D).2 (by linarith)⟩
  have hw : w ∈ Ioo (0:ℝ) 1 := ⟨div_pos zero_lt_one D, (div_lt_one D).2 (by linarith)⟩
  have he : w = boundary a b z := by
    unfold w z boundary
    field_simp
    ring
  refine ⟨z,w,hz,hw,he,sub_eq_zero.mp ?_⟩
  obtain ⟨h1,h2⟩ := factors_on_boundary ha hb hab hz he
  rw [log_difference ha hb hab hz hw, h1, h2]
  have Z := sub_pos.mpr hz.2
  have J := add_pos hb (mul_pos B hz.1)
  have u : (1-a-b-(1-b)*z)/((1-a)*(1-a-b)*(1-z)) = 1 := by
    apply (div_eq_iff (mul_pos (mul_pos A T) Z).ne').2
    unfold z
    field_simp
    ring
  have v : (1-a)*z/((1-a-b)*(b+(1-b)*z)) = 1 := by
    apply (div_eq_iff (mul_pos T J).ne').2
    unfold z
    field_simp
    ring
  simp [u,v]

/-- Corollary 1(iv), both directions. The spread is bounded for every pair of
states exactly when (25) holds at every log weight. -/
theorem eligible_iff_spread {τ : S → ℝ} {χ : S → ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b < 1)
    (hτ : ∀ s, 0 < τ s) (h : Static a b τ χ) :
    Eligible a b χ ↔ ∀ s t, τ s / τ t ≤ threshold a b := by
  have A : 0 < 1-a := by linarith
  have B : 0 < 1-b := by linarith
  have R := threshold_pos ha hb hab
  have Fanti := strictAnti_F ha hb
  constructor
  · intro he s t
    obtain ⟨z,w,hz,hw,heq,hval⟩ := spread_attained ha hb hab
    let k := F a b z + log (τ t)
    have ht : χ t k = z := Fanti.injOn (h t k).1 hz (by rw [(h t k).2]; unfold k; ring)
    have hpair := (le_max_right _ _).trans ((he k s t).trans (min_le_right _ _))
    rw [ht,mul_comm] at hpair
    have hsw : χ s k ≤ w := by
      rw [heq, boundary]
      exact (le_div_iff₀ A).2 hpair
    have hh := Fanti.antitoneOn (h s k).1 hw hsw
    rw [← log_le_log_iff (div_pos (hτ s) (hτ t)) R, log_div (hτ s).ne' (hτ t).ne', hval]
    rw [(h s k).2] at hh
    unfold k at hh
    linarith
  · intro he
    apply eligible_of_pairs ha hb h
    intro k s t
    by_contra! hfail
    let w := boundary a b (χ t k)
    have hless : w < χ s k := by
      apply (div_lt_iff₀ A).2
      rw [mul_comm (χ s k)]
      exact hfail
    have hw : w ∈ Ioo (0:ℝ) 1 :=
      ⟨div_pos (add_pos hb (mul_pos B (h t k).1.1)) A, hless.trans (h s k).1.2⟩
    have hh := Fanti hw (h s k).1 hless
    have hl := spread_lower_bound ha hb hab (h t k).1 hw rfl
    have hu := log_le_log (div_pos (hτ s) (hτ t)) (he s t)
    rw [log_div (hτ s).ne' (hτ t).ne'] at hu
    rw [(h t k).2] at hl
    rw [(h s k).2] at hh
    linarith
end Spread

/-- Corollary 1(iii), including its converse. -/
theorem eligible_iff_common {τ : S → ℝ} {χ : S → ℝ → ℝ} {γ : ℝ}
    (hg : 2 < γ) (hτ : ∀ s, 0 < τ s) (h : Static (1/γ) (1/γ) τ χ) :
    Eligible (1/γ) (1/γ) χ ↔ ∀ s t, τ s / τ t ≤ (γ/(γ-2)) ^ (2*γ) := by
  have hγ : 0 < γ := by linarith
  have hp := one_div_pos.mpr hγ
  have hsum : 1/γ+1/γ < 1 := by
    rw [← add_div, div_lt_one hγ]
    linarith
  rw [eligible_iff_spread hp hp hsum hτ h]
  have hh : threshold (1/γ) (1/γ) = (γ/(γ-2)) ^ (2*γ) := by
    have hg' : 0 < γ - 2 := by linarith
    have he : 1-1/γ-1/γ = (γ/(γ-2))⁻¹ := by
      rw [inv_div]
      field_simp
      ring
    rw [threshold, sub_self, Real.rpow_zero, one_mul, one_div_one_div, he,
      Real.inv_rpow (div_pos hγ hg').le, Real.rpow_neg (div_pos hγ hg').le, inv_inv, two_mul]
  rw [hh]

/-- The original consumption units in (23) imply the normalized log equation.
The static criterion therefore applies to arbitrary state dependent tastes. -/
theorem static_of_sharing {g₁ g₂ : ℝ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    {θ₁ θ₂ E : S → ℝ} (hθ₁ : ∀ s, 0 < θ₁ s) (hθ₂ : ∀ s, 0 < θ₂ s)
    {c₁ c₂ : S → ℝ → ℝ} (hc₁ : ∀ s k, 0 < c₁ s k) (hc₂ : ∀ s k, 0 < c₂ s k)
    (hclear : ∀ s k, c₁ s k + c₂ s k = E s)
    (hshare : ∀ s k, g₁ * log (c₁ s k) - g₂ * log (c₂ s k) = k + log (θ₁ s / θ₂ s)) :
    Static (1/g₁) (1/g₂) (fun s => θ₂ s / θ₁ s * E s ^ (g₁-g₂))
      (fun s k => g₁ * c₂ s k / (g₁ * c₂ s k + g₂ * c₁ s k)) := by
  intro s k
  have X := hc₁ s k
  have Y := hc₂ s k
  have H := hclear s k
  have hE : 0 < E s := H ▸ add_pos X Y
  have hx : c₁ s k / E s ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos X hE, (div_lt_one hE).2 (by linarith)⟩
  have hy : 1-c₁ s k / E s = c₂ s k / E s := by
    field_simp
    linarith
  have hh := share_recovery (one_div_pos.mpr hg₁) (one_div_pos.mpr hg₂) hx
  dsimp only at hh
  rw [hy] at hh
  have he :
      1/g₂ * (c₂ s k / E s) / (1/g₂ * (c₂ s k / E s) + 1/g₁ * (c₁ s k / E s)) =
      g₁*c₂ s k / (g₁*c₂ s k + g₂*c₁ s k) := by
    field_simp
    ring
  rw [he] at hh
  refine ⟨hh.1, ?_⟩
  dsimp only
  rw [F, hh.2.1, hh.2.2, log_div X.ne' hE.ne', log_div Y.ne' hE.ne',
    log_mul (div_pos (hθ₂ s) (hθ₁ s)).ne' (Real.rpow_pos_of_pos hE _).ne',
    log_rpow hE, log_div (hθ₂ s).ne' (hθ₁ s).ne', one_div, one_div, div_inv_eq_mul, div_inv_eq_mul]
  have h' := hshare s k
  rw [log_div (hθ₁ s).ne' (hθ₂ s).ne'] at h'
  linarith only [h']

/-- A continuous shock-independent choice of η in (25). A finite maximum
already suffices, even when the upper and lower envelopes touch. -/
theorem continuous_selector [Fintype S] {τ : S → ℝ} {χ : S → ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (h : Static a b τ χ) (he : Eligible a b χ)
    (hc : ∀ s, Continuous (χ s)) :
    ∃ η : ℝ → ℝ, Continuous η ∧ (∀ k, η k ∈ Icc (0:ℝ) 1) ∧
      ∀ s k, (1-a)*χ s k ≤ η k ∧ η k ≤ b + (1-b)*χ s k := by
  classical
  have go : ∀ I : Finset S, ∃ η : ℝ → ℝ, Continuous η ∧ (∀ k, η k ∈ Icc (0:ℝ) 1) ∧
      (∀ s ∈ I, ∀ k, (1-a)*χ s k ≤ η k) ∧ (∀ t k, η k ≤ b+(1-b)*χ t k) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 0, continuous_const, fun _ => ⟨le_rfl,zero_le_one⟩,
        by simp, fun t k => (h t k).1.1.le.trans (le_upper hb (h t k).1)⟩
    | @insert s I _ ih =>
      obtain ⟨η,cη,bη,lη,uη⟩ := ih
      refine ⟨fun k => max (η k) ((1-a)*χ s k),
        cη.max (continuous_const.mul (hc s)), fun k => ⟨(bη k).1.trans (le_max_left _ _),
          max_le (bη k).2 ((lower_le ha (h s k).1).trans (h s k).1.2.le)⟩, ?_, ?_⟩
      · intro t ht k
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact le_max_right _ _
        · exact (lη t ht k).trans (le_max_left _ _)
      · intro t k
        exact max_le (uη t k) ((le_max_right _ _).trans
          ((he k s t).trans (min_le_right _ _)))
  obtain ⟨η,cη,bη,lη,uη⟩ := go Finset.univ
  exact ⟨η,cη,bη,fun s k => ⟨lη s (Finset.mem_univ _) k, uη s k⟩⟩

/-- Strict sign in (27), given the interval in (26). -/
theorem weighted_sign {D x y e₁ e₂ r : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < D)
    (h₁ : 0 < e₁) (h₂ : 0 < e₂) (hs : e₁ + e₂ < x + y)
    (hl : -D/x ≤ r) (hu : r ≤ D/y) :
    0 < D + r*(x-e₁) ∧ 0 < D - r*(y-e₂) := by
  rw [div_le_iff₀ hx] at hl
  rw [le_div_iff₀ hy] at hu
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · constructor
    · nlinarith [mul_neg_of_neg_of_pos hr h₁]
    · nlinarith [mul_neg_of_neg_of_pos hr (show 0 < x+y-e₂ by linarith)]
  · simp [hd]
  · constructor
    · nlinarith [mul_pos hr (show 0 < x+y-e₁ by linarith)]
    · nlinarith [mul_pos hr h₂]

end MarkovEquilibrium.TwoCriterion
