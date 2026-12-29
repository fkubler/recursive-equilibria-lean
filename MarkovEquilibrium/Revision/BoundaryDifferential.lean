import MarkovEquilibrium.Revision.BoundaryAlgebra

/-! Appendix A. Differentiate each formula at a point where it is active. -/

noncomputable section
open scoped BigOperators
open Finset
attribute [local instance] Classical.propDecidable

namespace MarkovEquilibrium.Revision.Boundary
open FiniteMarket FinitePrimitives Model

/-- The function has a derivative at t bounded above by R. -/
def Upper (f : ℝ → ℝ) (t R : ℝ) := ∃ d, HasDerivAt f d t ∧ d ≤ R

theorem upper_sum {I : Type*} (s : Finset I) (f : I → ℝ → ℝ)
    (t : ℝ) (R : I → ℝ) (h : ∀ i ∈ s, Upper (f i) t (R i)) :
    Upper (fun r => ∑ i ∈ s, f i r) t (∑ i ∈ s, R i) := by
  unfold Upper at h
  choose! d hd hd' using h
  exact ⟨∑ i ∈ s, d i, HasDerivAt.sum hd, Finset.sum_le_sum hd'⟩

theorem deriv_pow {P : ℝ → ℝ} {t v : ℝ} (h : HasDerivAt P (P t * v) t)
    (hp : 0 < P t) (r : ℝ) :
    HasDerivAt (fun s => P s ^ r) (P t ^ r * (r * v)) t := by
  convert h.rpow_const (p := r) (Or.inl hp.ne') using 1
  rw [Real.rpow_sub_one hp.ne' r]
  field_simp [hp.ne']
  ring

theorem deriv_product {P c : ℝ → ℝ} {t v u m q : ℝ}
    (hP : HasDerivAt P (P t * v) t) (hp : 0 < P t)
    (hu : u = q * P t ^ q * v)
    (hc : HasDerivAt c (c t * m) t) :
    HasDerivAt (fun s => u * (P s ^ (1-q) * c s))
      (q * (P t * c t) * v * ((1-q)*v+m)) t := by
  convert ((deriv_pow hP hp (1-q)).mul hc).const_mul u using 1
  rw [hu]
  have hid : P t ^ q * P t ^ (1-q) = P t := by
    rw [← Real.rpow_add hp,show q + (1-q) = (1:ℝ) by ring,Real.rpow_one]
  linear_combination -q * c t * v * ((1-q)*v+m) * hid

theorem deriv_free {P : ℝ → ℝ} {t v u q σ a μ ε e : ℝ}
    (hP : HasDerivAt P (P t * v) t) (hp : 0 < P t)
    (hu : u = q * P t ^ q * v) (hq : 0 ≤ q)
    (hσ : 1-q ≤ σ) (ha : 0 < a) (hμ : 0 < μ) (he : 0 ≤ e) (hε : ε ≤ 1) :
    Upper (fun s => u * (P s ^ (1-q) * (a ^ σ * P s ^ (-σ) * μ ^ (-σ))))
      t ((1-ε)/4 * (P t * e * v^2)) := by
  let c := fun s => a ^ σ * P s ^ (-σ) * μ ^ (-σ)
  have hc : HasDerivAt c (c t * (-σ*v)) t := by
    convert ((deriv_pow hP hp (-σ)).const_mul (a^σ)).mul_const (μ ^ (-σ)) using 1
    dsimp [c]
    ring
  refine ⟨_,deriv_product hP hp hu hc,?_⟩
  have hc0 : 0 < c t := by unfold c; positivity
  have h₁ : 0 ≤ q * (P t * c t) * v^2 * (σ-(1-q)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hσ)
  have h₂ : 0 ≤ (1-ε)/4 * (P t * e * v^2) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hε) (by norm_num)) (by positivity)
  dsimp [c] at h₁
  linarith only [h₁,h₂]

variable {I : Type*} [Fintype I]

open CES in
private theorem demand_derivative
    (t σ : ℝ) (b e : I → ℝ) (P : ℝ → I → ℝ) (dp : I → ℝ)
    (hP : ∀ i, HasDerivAt (fun t => P t i) (dp i) t)
    (hp : ∀ i, 0 < P t i)
    (hI : income e (P t) ≠ 0) (hZ : denominator σ b (P t) ≠ 0)
    (i : I) :
    HasDerivAt (fun t => CES.demand σ b e (P t) i)
      (CES.demand σ b e (P t) i *
        (weightedMean (incomeShare e (P t)) (relativeChange (P t) dp) -
          σ * relativeChange (P t) dp i -
          (1 - σ) * weightedMean (expenditureShare σ b (P t))
            (relativeChange (P t) dp))) t := by
  have hId : HasDerivAt (fun t => income e (P t))
      (income e (P t) *
        weightedMean (incomeShare e (P t)) (relativeChange (P t) dp)) t := by
    rw [← income_derivative_identity e (P t) dp hp hI]
    unfold income
    exact HasDerivAt.sum fun j _ => (hP j).mul_const (e j)
  have hZd : HasDerivAt (fun t => denominator σ b (P t))
      (denominator σ b (P t) * (1 - σ) *
        weightedMean (expenditureShare σ b (P t)) (relativeChange (P t) dp)) t := by
    rw [← denominator_derivative_identity σ b (P t) dp hp hZ]
    unfold denominator
    apply HasDerivAt.sum
    intro j _
    have h := ((hP j).rpow_const (p := 1 - σ) (Or.inl (ne_of_gt (hp j)))).const_mul (b j)
    simpa only [show (1 - σ) - 1 = -σ by ring] using h
  have hpd : HasDerivAt (fun t => (P t i) ^ (-σ))
      ((-σ) * relativeChange (P t) dp i * (P t i) ^ (-σ)) t := by
    have h := (hP i).rpow_const (p := -σ) (Or.inl (ne_of_gt (hp i)))
    convert h using 1
    rw [Real.rpow_sub_one (ne_of_gt (hp i)) (-σ)]
    unfold relativeChange
    ring
  have h := ((hId.mul_const (b i)).mul hpd).div hZd hZ
  convert h using 1
  unfold CES.demand
  field_simp [hZ]
  ring

theorem deriv_block (P : ℝ → I → ℝ) (b e u v : I → ℝ) (t q σ ε K : ℝ)
    (hP : ∀ i, HasDerivAt (fun s => P s i) (P t i * v i) t)
    (hp : ∀ i, 0 < P t i) (hu : ∀ i, u i = q * P t i ^ q * v i)
    (hq : 0 ≤ q) (hσ : 1-q ≤ σ)
    (hb : ∀ i, 0 < b i) (he : ∀ i, 0 ≤ e i) (hepos : ∃ i, 0 < e i)
    (hK : 0 ≤ K)
    (hcase : ε = 0 ∨ ε = gain q K ∧ ∀ i, CES.demand σ b e (P t) i ≤ K * e i) :
    Upper (fun s => ∑ i, u i * (P s i ^ (1-q) * CES.demand σ b e (P s) i)) t
      (∑ i, (1-ε)/4 * (P t i * e i * (v i)^2)) := by
  haveI : Nonempty I := ⟨Classical.choose hepos⟩
  let A := CES.expenditureShare σ b (P t)
  let E := CES.incomeShare e (P t)
  let W := CES.income e (P t)
  let c := fun s => CES.demand σ b e (P s)
  let m := fun i => weightedMean E v - σ * v i - (1-σ) * weightedMean A v
  have hw : 0 < W := CES.income_pos_of_positive_endowment e _ he hp hepos
  have hz := CES.denominator_pos σ b (P t) hb hp
  have ha : ∀ i, A i = P t i * c t i / W :=
    CES.expenditureShare_eq σ b e _ hp hw.ne' hz.ne'
  have heq : ∀ i, E i = P t i * e i / W := fun _ => rfl
  have hv : CES.relativeChange (P t) (fun i => P t i * v i) = v := by
    funext i
    unfold CES.relativeChange
    exact mul_div_cancel_left₀ _ (hp i).ne'
  have hd (i : I) : HasDerivAt (fun s => c s i) (c t i * m i) t := by
    have h := demand_derivative t σ b e P (fun j => P t j * v j) hP hp hw.ne' hz.ne' i
    rw [hv] at h
    exact h
  have hc (i : I) : HasDerivAt (fun s => u i * (P s i ^ (1-q) * c s i))
      (W * (q * A i * v i * ((1-q)*v i+m i))) t := by
    convert deriv_product (hP i) (hp i) (hu i) (hd i) using 1
    rw [ha]
    field_simp [hw.ne']
  refine ⟨_,HasDerivAt.sum (u := Finset.univ) (fun i _ => hc i),?_⟩
  have hcase' : ε = 0 ∨ ε = gain q K ∧ ∀ i, A i ≤ K * E i := by
    rcases hcase with h | ⟨h,hh⟩
    · exact Or.inl h
    refine Or.inr ⟨h,fun i => ?_⟩
    rw [ha,heq,← mul_div_assoc,mul_left_comm K]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hh i) (hp i).le) hw.le
  have hbnd := block_bound A E v q σ ε K hq hσ
    (CES.expenditureShare_sum _ _ _ hz.ne') (CES.incomeShare_sum _ _ hw.ne')
    (fun i => (CES.expenditureShare_pos σ b (P t) hb hp i).le)
    (CES.incomeShare_nonneg e _ he hp hw) hK hcase'
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hbnd hw.le).trans_eq ?_
  unfold secondMoment
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [heq]
  field_simp [hw.ne']
  ring

end MarkovEquilibrium.Revision.Boundary
