import MarkovEquilibrium.BranchSelection
import MarkovEquilibrium.FiniteOptimality

/-!
# The actual finite auxiliary markets M₁ and M₂ in Table 3

Households 0,1,2 are A,B,C. Dates 0,1,2 are b,n,t. The parameter i=true
selects b₁ and i=false selects b₂. The final date is the lumped annuity.
-/

noncomputable section
namespace MarkovEquilibrium.Branch
open Model FinitePrimitives
open scoped BigOperators
attribute [local simp] Matrix.cons_val_two Fin.le_def Fin.lt_def
set_option maxHeartbeats 800000

abbrev I := Fin 3
abbrev Triple := I → ℝ
abbrev Plan := I → I → ℝ

def chain : RootedTree I where
  root := 0
  parent := ![0,0,1]
  depth := Fin.val
  parent_root := rfl
  depth_root := rfl
  depth_eq_zero := by intro i hi; exact Fin.ext hi
  depth_parent := by intro i hi; fin_cases i <;> first | rfl | exact (hi rfl).elim

theorem ancestor (i j : I) : chain.Ancestor i j ↔ i ≤ j := by
  constructor
  · rintro ⟨k,hk,rfl⟩
    have hd : k ≤ 2 := le_trans hk (by change j.val ≤ 2; omega)
    interval_cases k <;> fin_cases j <;> decide
  · intro h
    refine ⟨j.val-i.val, Nat.sub_le _ _, ?_⟩
    fin_cases i <;> fin_cases j <;> first | rfl | exact (False.elim ((by decide : ¬ _) h))

def coef (i : Bool) (h t : I) : ℝ :=
  ![if i then ![RA1,RB1,RC1] else ![RA2,RB2,RC2],
    ![RAn,RBn,RCn], ![RAt,RBt,RCt]] t h

def endow (i : Bool) (h t : I) : ℝ :=
  ![if i then ![eA1,eB1,eC1] else ![eA2,eB2,eC2],
    ![eAn,eBn,eCn], ![eAt,eBt,eCt]] t h

def supply (i : Bool) : Triple := ![if i then E1 else E2, En, Et]

def μ : Triple := ![1,5,1]

theorem coef_pos (i : Bool) (h t : I) : 0 < coef i h t := by
  cases i <;> fin_cases h <;> fin_cases t <;>
    norm_num [coef,RA1,RB1,RC1,RA2,RB2,RC2,RAn,RBn,RCn,RAt,RBt,RCt]

theorem μpos (h : I) : 0 < μ h := by fin_cases h <;> norm_num [μ]

/-- α = R³ / λ* and μ = 1 / λ* as in equation (36). -/
def market (i : Bool) : FiniteEconomy I I where
  households_nonempty := inferInstance
  tree := chain
  gamma := fun _ => 3
  gamma_pos := by intro; norm_num
  a := fun h t => (coef i h t)^3 * μ h
  a_pos := fun h t => mul_pos (pow_pos (coef_pos i h t) _) (μpos h)
  floor := endow i
  floor_nonneg := by
    intro h t
    cases i <;> fin_cases h <;> fin_cases t <;>
      norm_num [endow,eA1,eB1,eC1,eA2,eB2,eC2,eAn,eBn,eCn,eAt,eBt,eCt]
  resources := supply i
  slack_pos := by
    intro t
    cases i <;> fin_cases t <;>
      norm_num [endow,supply,Fin.sum_univ_succ,E1,E2,En,Et,d1,d2,dn,dt,
        eA1,eB1,eC1,eA2,eB2,eC2,eAn,eBn,eCn,eAt,eBt,eCt]
  mu := μ
  mu_pos := μpos

def xb (i : Bool) := if i then X₁ 1 1 else X₂ 1 1
def xt (y : ℝ) := XT y / R y
def zb (y : ℝ) := (Nᵦ y*(RAt+RCt)) / (R y*RBn)
def xs (i : Bool) (y : ℝ) : Triple := ![xb i, y*xt y, xt y]
def factor (y : ℝ) : Triple := ![1,zb y,1]
def power (y : ℝ) (h t : I) : ℝ := if t = 0 then 1 else factor y h
def prices (i : Bool) (y : ℝ) : Triple := fun t => xs i y t ^ 3
def consumption (i : Bool) (y : ℝ) : Plan :=
  fun h t => coef i h t * power y h t / xs i y t
def multipliers (y : ℝ) : Plan :=
  fun h t => if t = 1 then μ h - μ h / factor y h ^ 3 else 0

theorem xb_pos (i : Bool) : 0 < xb i := by
  cases i <;> norm_num [xb,X₁,X₂,E1,E2,RA1,RB1,RC1,RA2,RB2,RC2,eA1,eB1,eC1,eA2,eB2,eC2,d1,d2]

variable {y : ℝ} (hy : StrictContinuation y)
include hy

theorem xt_pos : 0 < xt y := div_pos (XT_pos y) hy.price

theorem zb_gt : 1 < zb y :=
  (one_lt_div (mul_pos hy.price (by norm_num [RBn]))).mpr hy.cutB

theorem factor_ge (h : I) : 1 ≤ factor y h := by
  have hb := zb_gt hy
  fin_cases h <;> simp [factor,hb.le]

theorem power_pos (h t : I) : 0 < power y h t := by
  unfold power
  split
  · exact zero_lt_one
  · exact lt_of_lt_of_le zero_lt_one (factor_ge hy h)

theorem xs_pos (i : Bool) (t : I) : 0 < xs i y t := by
  fin_cases t
  · exact xb_pos i
  · exact mul_pos hy.pos (xt_pos hy)
  · exact xt_pos hy

theorem allocation_pos (i : Bool) (h t : I) : 0 < consumption i y h t :=
  div_pos (mul_pos (coef_pos i h t) (power_pos hy h t)) (xs_pos hy i t)

theorem multiplier_nonneg (h t : I) : 0 ≤ multipliers y h t := by
  have hf := one_le_pow₀ (factor_ge hy h) (n:=3)
  unfold multipliers
  split
  · exact sub_nonneg.mpr (div_le_self (μpos h).le hf)
  · exact le_rfl

omit hy in
theorem effective (i : Bool) (h t : I) :
    effectiveQ (market i) (multipliers y) h t = μ h / power y h t ^ 3 := by
  fin_cases t <;> simp [effectiveQ,market,ancestor,Fin.sum_univ_succ,multipliers,power]

theorem effective_pos (i : Bool) (h t : I) :
    0 < effectiveQ (market i) (multipliers y) h t := by
  rw [effective]
  exact div_pos (μpos h) (pow_pos (power_pos hy h t) _)

theorem stationarity (i : Bool) (h t : I) :
    (market i).a h t * Real.rpow (consumption i y h t) (-(market i).gamma h) =
      prices i y t * effectiveQ (market i) (multipliers y) h t := by
  rw [effective]
  change (coef i h t)^3 * μ h * (consumption i y h t)^(-(3:ℝ)) = _
  rw [Real.rpow_neg (allocation_pos hy i h t).le, show (3 : ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  unfold consumption prices
  field_simp [(xs_pos hy i t).ne', (power_pos hy h t).ne', (coef_pos i h t).ne']
  ring

theorem n_clear : RAn + RBn * zb y + RCn = En * (y * xt y) := by
  have rb : 0 < RBn := by norm_num [RBn]
  have pr := hy.price
  have e := hy.cleared
  unfold P₀ A C L at e
  unfold xt zb XT
  field_simp
  linear_combination -(R y * RBn)*e

theorem t_clear : RAt + RBt * zb y + RCt = Et * xt y := by
  have rb : 0 < RBn := by norm_num [RBn]
  have pr := hy.price
  unfold xt zb XT
  field_simp
  unfold R ratioB
  field_simp
  ring

theorem clearing (i : Bool) (t : I) :
    ∑ h, consumption i y h t = (market i).resources t := by
  simp only [consumption, ← Finset.sum_div]
  apply (div_eq_iff (xs_pos hy i t).ne').mpr
  fin_cases t
  · cases i <;> norm_num [coef,power,Fin.sum_univ_succ,xs,xb,market,supply,X₁,X₂,
      E1,E2,RA1,RB1,RC1,RA2,RB2,RC2,eA1,eB1,eC1,eA2,eB2,eC2,d1,d2]
  · simpa [coef,power,Fin.sum_univ_succ,xs,market,supply,factor,add_assoc] using n_clear hy
  · simpa [coef,power,Fin.sum_univ_succ,xs,market,supply,factor,add_assoc] using t_clear hy

end MarkovEquilibrium.Branch

