import MarkovEquilibrium.TwoSharing

/-!
Section 5, Theorem 2, Step 1. Construct both integrating factors from
the economy without a differentiability or monotonicity premise.
-/
noncomputable section
namespace MarkovEquilibrium.TwoSharing.Economy
open Set Real Filter TwoCriterion TwoAcyclic MeasureTheory
open scoped Topology
variable {S : Type*} (d : Economy S)

def D (s : S) (k : ℝ) : ℝ :=
  d.c₁ s k * d.c₂ s k / (d.γ₁*d.c₂ s k + d.γ₂*d.c₁ s k)
def χ (s : S) (k : ℝ) : ℝ :=
  d.γ₁*d.c₂ s k / (d.γ₁*d.c₂ s k + d.γ₂*d.c₁ s k)
def τ (s : S) : ℝ := d.θ₂ s / d.θ₁ s * d.E s ^ (d.γ₁-d.γ₂)

lemma τ_pos (s : S) : 0 < d.τ s :=
  mul_pos (div_pos (d.ht₂ s) (d.ht₁ s)) (Real.rpow_pos_of_pos (d.hE _) _)

lemma denom_pos (s : S) (k : ℝ) : 0 < d.γ₁*d.c₂ s k + d.γ₂*d.c₁ s k :=
  add_pos (mul_pos d.hg₁ (d.pos₂ _ _)) (mul_pos d.hg₂ (d.pos₁ _ _))

lemma D_pos (s : S) (k : ℝ) : 0 < d.D s k :=
  div_pos (mul_pos (d.pos₁ _ _) (d.pos₂ _ _)) (d.denom_pos _ _)

lemma χ_cont (s : S) : Continuous (d.χ s) :=
  (continuous_const.mul (d.cont₂ s)).div
    ((continuous_const.mul (d.cont₂ s)).add (continuous_const.mul (d.cont₁ s)))
    (fun k => (d.denom_pos s k).ne')

theorem sharing_eq (s : S) (k : ℝ) :
    d.γ₁*log (d.c₁ s k) - d.γ₂*log (d.c₂ s k) = k + log (d.θ₁ s / d.θ₂ s) :=
  sub_eq_iff_eq_add.mp (d.κ_c s k)

theorem static_eq : Static (1/d.γ₁) (1/d.γ₂) d.τ d.χ :=
  static_of_sharing d.hg₁ d.hg₂ d.ht₁ d.ht₂ d.pos₁ d.pos₂ d.clear d.sharing_eq

theorem m_ratio (s : S) (k : ℝ) : d.m₁ s k = exp (-k) * d.m₂ s k := by
  apply Real.log_injOn_pos (d.mu₁ s k) (mul_pos (exp_pos _) (d.mu₂ s k))
  rw [log_mul (exp_pos _).ne' (d.mu₂ s k).ne', log_exp, m₁, m₂,
    log_mul (d.ht₁ s).ne' (Real.rpow_pos_of_pos (d.pos₁ s k) _).ne',
    log_mul (d.ht₂ s).ne' (Real.rpow_pos_of_pos (d.pos₂ s k) _).ne',
    log_rpow (d.pos₁ s k), log_rpow (d.pos₂ s k)]
  have e := d.sharing_eq s k
  rw [log_div (d.ht₁ s).ne' (d.ht₂ s).ne'] at e
  linarith only [e]

theorem c₁_deriv (s : S) (k : ℝ) : HasDerivAt (d.c₁ s) (d.D s k) k := by
  have X := d.pos₁ s k
  have Y := d.pos₂ s k
  have Y' := show 0 < d.E s - d.c₁ s k from Y
  have hκ : HasDerivAt (d.κ s) (d.γ₁*(1/d.c₁ s k) - d.γ₂*(-1/d.c₂ s k)) (d.c₁ s k) :=
    ((((hasDerivAt_id' _).log X.ne').const_mul _).sub
      ((((hasDerivAt_id' _).const_sub (d.E s)).log Y'.ne').const_mul _)).sub_const _
  have hq : d.γ₁*(1/d.c₁ s k) - d.γ₂*(-1/d.c₂ s k) = (d.D s k)⁻¹ := by
    rw [D, inv_div]
    field_simp
    ring
  rw [hq] at hκ
  have hc := HasDerivAt.of_local_left_inverse (d.cont₁ s).continuousAt hκ
    (inv_ne_zero (d.D_pos s k).ne') (Eventually.of_forall (d.κ_c s))
  rwa [inv_inv] at hc

theorem c₂_deriv (s : S) (k : ℝ) : HasDerivAt (d.c₂ s) (-d.D s k) k :=
  (d.c₁_deriv s k).const_sub (d.E s)

theorem m₁_deriv (s : S) (k : ℝ) : HasDerivAt (d.m₁ s) (-d.χ s k * d.m₁ s k) k := by
  have X := d.pos₁ s k
  have hg := d.denom_pos s k
  have hm := ((d.c₁_deriv s k).rpow_const (p := -d.γ₁) (Or.inl X.ne')).const_mul (d.θ₁ s)
  rw [Real.rpow_sub_one X.ne'] at hm
  convert hm using 1
  rw [χ,D,m₁]
  field_simp
  ring

theorem η_bounds {s : S} {k η : ℝ}
    (hl : (1-1/d.γ₁)*d.χ s k ≤ η) (hu : η ≤ 1/d.γ₂+(1-1/d.γ₂)*d.χ s k) :
    -d.D s k / d.c₁ s k ≤ η-d.χ s k ∧ η-d.χ s k ≤ d.D s k / d.c₂ s k := by
  have X := d.pos₁ s k
  have Y := d.pos₂ s k
  have hg := d.denom_pos s k
  have a := d.hg₁
  have b := d.hg₂
  have h₁ : -d.D s k / d.c₁ s k = (1-1/d.γ₁)*d.χ s k - d.χ s k := by
    rw [χ,D]
    field_simp
    ring
  have h₂ : d.D s k / d.c₂ s k = 1/d.γ₂+(1-1/d.γ₂)*d.χ s k - d.χ s k := by
    rw [χ,D]
    field_simp
    ring
  rw [h₁,h₂]
  exact ⟨sub_le_sub_right hl _,sub_le_sub_right hu _⟩

theorem strict_signs {s : S} {k η : ℝ}
    (hl : (1-1/d.γ₁)*d.χ s k ≤ η) (hu : η ≤ 1/d.γ₂+(1-1/d.γ₂)*d.χ s k) :
    0 < d.D s k + (η-d.χ s k)*(d.c₁ s k-d.e₁ s) ∧
    0 < d.D s k - (η-d.χ s k)*(d.c₂ s k-d.e₂ s) := by
  have e := d.η_bounds hl hu
  exact weighted_sign (d.pos₁ _ _) (d.pos₂ _ _) (d.D_pos _ _) (d.he₁ _) (d.he₂ _)
    (by rw [d.clear]; exact d.slack _) e.1 e.2

/-- The floor-dependent inequalities (35) on the range that is actually
used by the selection operator. -/
def FloorSigns (I : Set ℝ) (η : ℝ → ℝ) : Prop :=
  ∀ s k, k ∈ I →
    0 < d.D s k + (η k-d.χ s k)*(d.c₁ s k-d.e₁ s) ∧
    0 < d.D s k - (η k-d.χ s k)*(d.c₂ s k-d.e₂ s)

theorem local_factors {I : Set ℝ} (hI : Convex ℝ I) {η : ℝ → ℝ}
    (cη : Continuous η) (bη : ∀ k, η k ∈ Icc (0:ℝ) 1) (hη : d.FloorSigns I η) :
    ∃ ψ₁ ψ₂ : ℝ → ℝ, Continuous ψ₁ ∧ Continuous ψ₂ ∧
      (∀ k, 0 < ψ₁ k ∧ 0 < ψ₂ k) ∧ Monotone ψ₁ ∧ Antitone ψ₂ ∧
      ∀ s, (∀ k, ψ₁ k * d.m₁ s k = ψ₂ k * d.m₂ s k) ∧
        StrictMonoOn (fun k => ψ₁ k * d.g₁ s k) I ∧
        StrictAntiOn (fun k => ψ₂ k * d.g₂ s k) I := by
  let ψ₁ := fun k : ℝ => exp (∫ t in (0:ℝ)..k, η t)
  let ψ₂ := fun k : ℝ => exp (-k) * ψ₁ k
  have hp₁ : ∀ k, 0 < ψ₁ k := fun _ => exp_pos _
  have hp₂ : ∀ k, 0 < ψ₂ k := fun k => mul_pos (exp_pos _) (hp₁ k)
  have hd₁ : ∀ k, HasDerivAt ψ₁ (ψ₁ k * η k) k := by
    intro k
    exact (intervalIntegral.integral_hasDerivAt_right (cη.intervalIntegrable 0 k)
      cη.stronglyMeasurable.stronglyMeasurableAtFilter cη.continuousAt).exp
  have hd₂ : ∀ k, HasDerivAt ψ₂ (ψ₂ k * (η k-1)) k := by
    intro k
    convert ((hasDerivAt_id' k).neg.exp.mul (hd₁ k)) using 1
    unfold ψ₂
    ring
  refine ⟨ψ₁,ψ₂,continuous_iff_continuousAt.mpr (fun k => (hd₁ k).continuousAt),
    continuous_iff_continuousAt.mpr (fun k => (hd₂ k).continuousAt),
    fun k => ⟨hp₁ k,hp₂ k⟩,
    monotone_of_hasDerivAt_nonneg hd₁ (fun k => mul_nonneg (hp₁ k).le (bη k).1),
    antitone_of_hasDerivAt_nonpos hd₂ (fun k => mul_nonpos_of_nonneg_of_nonpos
      (hp₂ k).le (sub_nonpos.mpr (bη k).2)), ?_⟩
  intro s
  let priceFactor := fun k => ψ₁ k * d.m₁ s k
  have hp : ∀ k, 0 < priceFactor k := fun k => mul_pos (hp₁ k) (d.mu₁ s k)
  have hd : ∀ k, HasDerivAt priceFactor (priceFactor k * (η k-d.χ s k)) k := by
    intro k
    convert ((hd₁ k).mul (d.m₁_deriv s k)) using 1
    unfold priceFactor
    ring
  have he : ∀ k, ψ₁ k * d.m₁ s k = ψ₂ k * d.m₂ s k := by
    intro k
    rw [d.m_ratio]
    unfold ψ₂
    ring
  have hs := fun k (hk : k ∈ interior I) => hη s k (interior_subset hk)
  refine ⟨he, ?_, ?_⟩
  · apply strictMonoOn_of_hasDerivWithinAt_pos hI (f' := fun k =>
      priceFactor k * (d.D s k + (η k-d.χ s k)*(d.c₁ s k-d.e₁ s))) _
      _ (fun k hk => mul_pos (hp k) (hs k hk).1)
    · exact ((continuous_iff_continuousAt.mpr (fun k => (hd₁ k).continuousAt)).mul
        (d.cont_g₁ s)).continuousOn
    intro k _
    apply HasDerivAt.hasDerivWithinAt
    convert (hd k).mul ((d.c₁_deriv s k).sub_const (d.e₁ s)) using 1
    · funext x
      unfold priceFactor g₁
      ring
    · ring
  · apply strictAntiOn_of_hasDerivWithinAt_neg hI (f' := fun k =>
      -(priceFactor k * (d.D s k - (η k-d.χ s k)*(d.c₂ s k-d.e₂ s)))) _
      _ (fun k hk => neg_neg_of_pos (mul_pos (hp k) (hs k hk).2))
    · exact ((continuous_iff_continuousAt.mpr (fun k => (hd₂ k).continuousAt)).mul
        (d.cont_g₂ s)).continuousOn
    intro k _
    apply HasDerivAt.hasDerivWithinAt
    convert (hd k).mul ((d.c₂_deriv s k).sub_const (d.e₂ s)) using 1
    · funext x
      unfold priceFactor g₂
      rw [he]
      ring
    · ring

/-- Weighted flows are strictly monotone, while the factors themselves are
only weakly monotone. The same factors work simultaneously at all shocks. -/
theorem integrating_factors [Fintype S] (h : Eligible (1/d.γ₁) (1/d.γ₂) d.χ) :
    ∃ ψ₁ ψ₂ : ℝ → ℝ, Continuous ψ₁ ∧ Continuous ψ₂ ∧
      (∀ k, 0 < ψ₁ k ∧ 0 < ψ₂ k) ∧ Monotone ψ₁ ∧ Antitone ψ₂ ∧
      ∀ s, (∀ k, ψ₁ k * d.m₁ s k = ψ₂ k * d.m₂ s k) ∧
        StrictMono (fun k => ψ₁ k * d.g₁ s k) ∧ StrictAnti (fun k => ψ₂ k * d.g₂ s k) := by
  obtain ⟨η,cη,bη,hη⟩ := continuous_selector (one_div_pos.mpr d.hg₁) (one_div_pos.mpr d.hg₂)
    d.static_eq h d.χ_cont
  simpa only [strictMonoOn_univ, strictAntiOn_univ] using
    d.local_factors convex_univ cη bη (fun s k _ => d.strict_signs (hη s k).1 (hη s k).2)

end MarkovEquilibrium.TwoSharing.Economy
