import MarkovEquilibrium.Revision.Support
import MarkovEquilibrium.TwoPV
import MarkovEquilibrium.Sufficiency
import MarkovEquilibrium.Statements

import MarkovEquilibrium.CanonicalTree
import MarkovEquilibrium.Restriction

/-! A rational seven-shock calibration for the construction in Section 6.
The household labels are false and true. The parameter v is the floor of
the first household at b. We solve for four floors at the target ratios
to avoid floating point estimates. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven
open Model
set_option maxHeartbeats 1800000

inductive Shock | a | b | c | d | e | f | g deriving DecidableEq, Fintype
open Shock

theorem seven_shocks : Fintype.card Shock = 7 := by decide

def u : Shock → ℝ
  | a | b => 10000000000
  | c => 1/10000000000
  | _ => 1

def κ : Shock → ℝ
  | a => 1/100000000000000000000
  | b => 1/10000000000
  | c => 270000000270000000000000000000000000000000000000000000000000000000000000000000000/171217215999999999999999999999999999999999999999999999999999999999999973
  | d => 1/10000000000
  | e => 1/10000000000
  | f => 100000000000000000000000000000000000000000000000000
  | g => 1000000000000000000000000000000

def v₀ : ℝ := 637361290922877977269381693558397890008819234049765001842714380395716680880743877923318754172904940788665313070610686509108227139332552977196405193449060375713/637361290992156378529572535918282288675367860246853443749772464376622492620131787841606458326125311317717183523343707439122000873989349628263057728928805400000
def floor (v : ℝ) : Shock → Bool → ℝ
  | a, false => 59999999999/60000000000
  | a, true => 1/100000000000000000000
  | b, false => v
  | b, true => 70533333410666666685100000001560000000031999999999/648906666878266666689666666667500000000000000000000000000000
  | c, false => 713932379899688477587221542740256701908670129/21634314524898034356317171721606232200000000000000000000
  | c, true => 49999999969/50000000000
  | d, false => 1/10
  | d, true => 1000/1921
  | e, false => 1/10
  | e, true => 5/9
  | f, false => 1/20
  | f, true => 36125000000000000000360000000000000000000000000000867502505974611166381873921902919405705490779524684429/61412500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | g, false => 1/2
  | g, true => 1/10

def P : Shock → Shock → ℝ
  | a, a => 5/18
  | a, c => 171217215999999999999999999999999999999999999999999999999999999999999973/243000000000000000000000000000000000000000000000000000000000000000000000
  | a, d => 133837/7593750
  | a, e => 1/9000000000000000000000000000000000000000000000000000000000000000000000
  | c, c => 8999999999/9000000000
  | c, d => 1/9000000000
  | d, b | b, a | e, f | f, g | g, a => 1
  | _, _ => 0

lemma sum_shock (h : Shock → ℝ) : (∑ s, h s) = h a + h b + h c + h d + h e + h f + h g := by
  have h' : (Finset.univ : Finset Shock) = {a, b, c, d, e, f, g} := by decide
  rw [h']
  simp [add_assoc]

def Feasible (v : ℝ) := 0 < v ∧ v < 1 - floor 0 b true

lemma slack {v : ℝ} (hv : Feasible v) (s : Shock) : 0 < 1 - floor v s false - floor v s true := by
  cases s <;> norm_num [floor]
  have h := hv.2
  unfold floor at h
  linarith

def economy (v : ℝ) (hv : Feasible v) : Economy Bool Shock where
  beta := 9/10
  beta_pos := by norm_num
  beta_lt_one := by norm_num
  gamma := fun _ => 3
  gamma_pos := by intro; norm_num
  taste := fun i s => if i then κ s else κ s * u s ^ 3
  taste_pos := by intro i s; cases i <;> cases s <;> norm_num [κ, u]
  floor := fun i s => floor v s i
  floor_pos := by intro i s; cases i <;> cases s <;> norm_num [floor]; exact hv.1
  pledgeable := fun i s => if i then 1 - floor v s false - floor v s true else 0
  pledgeable_nonneg := by intro i s; cases i; exact le_rfl; exact (slack hv s).le
  pledgeable_sum_pos := by intro s; rw [Fintype.sum_bool]; simpa using slack hv s
  transition := P
  transition_nonneg := by intro s t; cases s <;> cases t <;> norm_num [P]
  transition_sum := by intro s; rw [sum_shock]; cases s <;> norm_num [P]

lemma unit_resources {v : ℝ} (hv : Feasible v) (s : Shock) : (economy v hv).resources s = 1 := by
  simp [Economy.resources, Economy.endowment, economy, Fintype.sum_bool]

def C (s : Shock) (x : ℝ) (i : Bool) : ℝ :=
  if i then 1 / (1 + u s * x) else u s * x / (1 + u s * x)

def m (s : Shock) (x : ℝ) : ℝ := κ s * (1 + u s * x) ^ 3

lemma u_pos (s : Shock) : 0 < u s := by cases s <;> norm_num [u]
lemma κ_pos (s : Shock) : 0 < κ s := by cases s <;> norm_num [κ]
lemma C_pos (s : Shock) {x : ℝ} (hx : 0 < x) (i : Bool) : 0 < C s x i := by
  have h := u_pos s
  cases i <;> simp only [C, Bool.false_eq_true, if_true, if_false] <;> positivity
lemma m_pos (s : Shock) {x : ℝ} (hx : 0 < x) : 0 < m s x :=
  mul_pos (κ_pos s) (pow_pos (add_pos one_pos (mul_pos (u_pos s) hx)) _)
lemma C_sum (s : Shock) {x : ℝ} (hx : 0 < x) : (∑ i, C s x i) = 1 := by
  have h := u_pos s
  rw [Fintype.sum_bool]
  change 1 / _ + u s * x / (1 + u s * x) = 1
  rw [← add_div, div_self (by positivity)]
lemma static {v : ℝ} (hv : Feasible v) (s : Shock) {x : ℝ} (hx : 0 < x) (i : Bool) :
    (economy v hv).taste i s * (C s x i) ^ (-(economy v hv).gamma i) =
      m s x / (if i then 1 else x^3) := by
  rw [show (economy v hv).gamma i = 3 from rfl, Real.rpow_neg (C_pos s hx i).le,
    show (3:ℝ) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h := (u_pos s).ne'
  have h' := (add_pos one_pos (mul_pos (u_pos s) hx)).ne'
  cases i <;> simp only [economy,C,m,if_true,if_false,Bool.false_eq_true] <;>
    field_simp [hx.ne'] <;> ring


end MarkovEquilibrium.Revision.Seven
