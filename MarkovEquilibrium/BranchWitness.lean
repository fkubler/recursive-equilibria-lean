import MarkovEquilibrium.BranchMarket

/-!
# Explicit solutions of the actual branch demand problems

The certificates verify the original finite optimization inequalities,
including alternatives with zero consumptions. The first and second markets
have identical incoming marginal values and different current consumption at
their common next shock. No optimality-to-KKT or existence premise is used.
-/

noncomputable section
namespace MarkovEquilibrium.Branch
open Model FinitePrimitives
attribute [local simp] Matrix.cons_val_two Fin.le_def Fin.lt_def
set_option maxHeartbeats 1200000

def W (i : Bool) (y : ℝ) (h t : I) :=
  finiteWealth (market i) h (prices i y) (consumption i y h) t

def cash (i : Bool) (y : ℝ) (h t : I) :=
  xs i y t ^ 2 * (coef i h t * power y h t - endow i h t * xs i y t)

theorem RAtC_pos : 0 < RAt+RCt := by norm_num [RAt,RCt]

theorem D_pos (y : ℝ) : 0 < D y := by
  unfold D ratioB RBt RBn
  positivity

variable {y : ℝ} (hy : StrictContinuation y)
include hy

theorem cash_eq (i : Bool) (h t : I) :
    prices i y t * (consumption i y h t - (market i).floor h t) = cash i y h t := by
  change xs i y t ^ 3 * (coef i h t * power y h t / xs i y t - endow i h t) = _
  unfold cash
  field_simp [(xs_pos hy i t).ne']
  ring

theorem W_b (i : Bool) (h : I) :
    W i y h 0 = cash i y h 0 + W i y h 1 := by
  have hdiff : W i y h 0 = prices i y 0 * (consumption i y h 0 - (market i).floor h 0)
      + W i y h 1 := by
    simp [W,finiteWealth,market,ancestor,Fin.sum_univ_succ]
  rw [hdiff,cash_eq hy]

theorem W_n (i : Bool) (h : I) :
    W i y h 1 = cash i y h 1 + cash i y h 2 := by
  rw [← cash_eq hy, ← cash_eq hy]
  simp [W,finiteWealth,market,ancestor,Fin.sum_univ_succ]

theorem W_t (i : Bool) (h : I) :
    W i y h 2 = cash i y h 2 := by
  rw [← cash_eq hy]
  simp [W,finiteWealth,market,ancestor,Fin.sum_univ_succ]

theorem scaled_wealth_A (i : Bool) :
    W i y 0 1 * (R y)^3 = WA y (R y) (XT y) := by
  rw [W_n hy]
  change ((y*xt y)^2*(RAn*1-eAn*(y*xt y)) + xt y ^ 2 * (RAt*1-eAt*xt y)) * _ = _
  unfold xt WA
  field_simp [hy.price.ne']
  ring

theorem scaled_wealth_C (i : Bool) :
    W i y 2 1 * (R y)^3 = WC y (R y) (XT y) := by
  rw [W_n hy]
  change ((y*xt y)^2*(RCn*1-eCn*(y*xt y)) + xt y ^ 2 * (RCt*1-eCt*xt y)) * _ = _
  unfold xt WC
  field_simp [hy.price.ne']
  ring

theorem scaled_wealth_B (i : Bool) : W i y 1 1 = 0 := by
  rw [W_n hy]
  change (y*xt y)^2*(RBn*zb y-1*(y*xt y)) + xt y ^ 2 * (RBt*zb y-eBt*xt y) = 0
  have hr : 0 < RBn := by norm_num [RBn]
  have hp := hy.price
  have ident : (RBn*y^2+RBt)*zb y = (y^3+eBt)*xt y := by
    unfold xt zb XT Nᵦ D ratioB
    field_simp
    ring
  linear_combination xt y ^ 2 * ident

theorem wealth_n_nonneg (i : Bool) (h : I) : 0 ≤ W i y h 1 := by
  have hp := pow_pos hy.price 3
  fin_cases h
  · apply nonneg_of_mul_nonneg_left _ hp
    exact (scaled_wealth_A hy i).symm ▸ hy.wealthA.le
  · exact le_of_eq (scaled_wealth_B hy i).symm
  · apply nonneg_of_mul_nonneg_left _ hp
    exact (scaled_wealth_C hy i).symm ▸ hy.wealthC.le

theorem wealth_terminal (i : Bool) (h : I) : 0 < W i y h 2 := by
  rw [W_t hy]
  unfold cash
  refine mul_pos (pow_pos (xs_pos hy i 2) _) (sub_pos.mpr ?_)
  have hr := hy.price
  fin_cases h
  · change eAt * xt y < RAt*1
    rw [mul_one,xt,← mul_div_assoc,div_lt_iff₀ hr]
    exact hy.terminalA
  · change eBt * xt y < RBt * zb y
    have hb : 0 < RBn := by norm_num [RBn]
    have he := mul_lt_mul_of_pos_right hy.terminalB RAtC_pos
    unfold xt XT zb
    calc
      _ = eBt * D y * (RAt + RCt) / R y := by ring
      _ < ratioB * Nᵦ y * (RAt+RCt) / R y := (div_lt_div_of_pos_right he hr)
      _ = _ := by unfold ratioB; field_simp; ring
  · change eCt * xt y < RCt*1
    rw [mul_one,xt,← mul_div_assoc,div_lt_iff₀ hr]
    exact hy.terminalC

theorem scaled_selector_one :
    W true y 2 0 * (R y)^3 = G₁ y (R y) (R y) (XT y) := by
  rw [W_b hy, add_mul, scaled_wealth_C hy]
  change (X₁ 1 1)^2 * (RC1*1-eC1*X₁ 1 1) * (R y)^3 + _ = _
  unfold G₁ X₁
  ring

theorem scaled_selector_two :
    W false y 0 0 * (R y)^3 = G₂ y (R y) (R y) (XT y) := by
  rw [W_b hy, add_mul, scaled_wealth_A hy]
  change (X₂ 1 1)^2 * (RA2*1-eA2*X₂ 1 1) * (R y)^3 + _ = _
  unfold G₂ X₂
  ring

def SelectorSlack (i : Bool) (x : ℝ) : Prop :=
  if i then 0 < G₁ x (R x) (R x) (XT x) else 0 < G₂ x (R x) (R x) (XT x)

theorem wealth_root (i : Bool) (hs : SelectorSlack i y) (h : I) : 0 < W i y h 0 := by
  have h0 := pow_pos hy.price 3
  by_cases hsel : h = if i then 2 else 0
  · apply pos_of_mul_pos_left _ h0.le
    subst h
    cases i
    · exact (scaled_selector_two hy).symm ▸ (show 0 < G₂ y (R y) (R y) (XT y) from hs)
    · exact (scaled_selector_one hy).symm ▸ (show 0 < G₁ y (R y) (R y) (XT y) from hs)
  rw [W_b hy]
  refine add_pos_of_pos_of_nonneg ?_ (wealth_n_nonneg hy i h)
  cases i <;> fin_cases h <;>
    norm_num [cash,coef,power,endow,xs,xb,X₁,X₂,E1,E2,
      RA1,RA2,RB1,RB2,RC1,RC2,eA1,eA2,eB1,eB2,eC1,eC2,d1,d2] at hsel ⊢
  exact hsel rfl

theorem finite_certificate (i : Bool) (hs : SelectorSlack i y) :
    FiniteKKT (market i) (prices i y) (consumption i y) (multipliers y) := by
  refine ⟨fun t => pow_pos (xs_pos hy i t) _, allocation_pos hy i, ?_,
    multiplier_nonneg hy, effective_pos hy i, stationarity hy i, ?_⟩
  · intro h
    refine ⟨fun t => (allocation_pos hy i h t).le, ?_⟩
    intro t
    change 0 ≤ W i y h t
    fin_cases t
    · exact (wealth_root hy i hs h).le
    · exact wealth_n_nonneg hy i h
    · exact (wealth_terminal hy i h).le
  · intro h t
    change multipliers y h t * W i y h t = 0
    fin_cases t
    · simp [multipliers]
    · fin_cases h <;> simp [multipliers,factor,scaled_wealth_B hy i]
    · simp [multipliers]

theorem finite_market_solution (i : Bool) (hs : SelectorSlack i y) :
    IsFiniteClearing (market i) (prices i y) (consumption i y) := by
  have hc := finite_certificate hy i hs
  exact ⟨hc.1, finiteKKT_isAuxiliaryDemand _ _ _ _ hc, clearing hy i⟩

theorem consA_eq (i : Bool) : consumption i y 0 1 = consA y := by
  change RAn * 1 / (y * xt y) = _
  unfold xt consA
  field_simp [hy.pos.ne',hy.price.ne',(XT_pos y).ne']

omit hy in
/-- At the actual Table 3 data the two branch markets admit genuine
clearing allocations, with all root floors slack and identical outgoing
marginal values at the branch nodes, but distinct next consumption. -/
theorem branch_market_witness :
    ∃ p q c d u v,
      IsFiniteClearing (market true) p c ∧ IsFiniteClearing (market false) q d ∧
      FiniteKKT (market true) p c u ∧ FiniteKKT (market false) q d v ∧
      (∀ h, 0 < finiteWealth (market true) h p (c h) 0 ∧
        0 < finiteWealth (market false) h q (d h) 0) ∧
      (∀ h, effectiveQ (market true) u h 0 = effectiveQ (market false) v h 0) ∧
      c 0 1 < 1/1000 ∧ 1/1000 < d 0 1 := by
  obtain ⟨h,l,_,_,_,_,sh,sl,h₁,h₂,ha,la⟩ := certified_selection
  refine ⟨prices true h, prices false l, consumption true h, consumption false l,
    multipliers h, multipliers l, finite_market_solution sh true h₁,
    finite_market_solution sl false h₂, finite_certificate sh true h₁,
    finite_certificate sl false h₂, fun j => ⟨wealth_root sh true h₁ j,wealth_root sl false h₂ j⟩,
    ?_, ?_, ?_⟩
  · intro j
    simp [effective,power]
  · rwa [consA_eq sh]
  · rwa [consA_eq sl]

end MarkovEquilibrium.Branch

