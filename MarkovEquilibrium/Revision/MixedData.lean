import MarkovEquilibrium.Revision.Support
import MarkovEquilibrium.TwoPV
import MarkovEquilibrium.Sufficiency
import MarkovEquilibrium.Statements

/-!
# Proposition 2. An exact three-shock calibration

The witness uses the transition pattern of Appendix C.5 and different
rational primitives. The two floors in state B are solved for at the
desired two-cycle (1, 19/20). All comparisons below are over the reals.
-/

noncomputable section
namespace MarkovEquilibrium.Revision.Mixed
open Model
set_option maxHeartbeats 1500000

inductive Shock | a | b | c deriving DecidableEq, Fintype
open Shock

def u : Shock → ℝ
  | a | b => 100
  | c => 1/100

def κ : Shock → ℝ
  | a => 1/10000
  | b => 1
  | c => 1000/39

def e : Shock → Bool → ℝ
  | a, false => 599/600
  | a, true  => 1/10000
  | b, false => 21012317462805143/21233664000000000
  | b, true  => 1152637756319/110592000000000
  | c, false => 8/2500
  | c, true  => 469/500

def P : Shock → Shock → ℝ
  | a, b => 1/40
  | a, c => 39/40
  | b, a | c, c => 1
  | _, _ => 0

lemma sum_shock (f : Shock → ℝ) : (∑ s, f s) = f a + f b + f c := by
  have h : (Finset.univ : Finset Shock) = {a, b, c} := by decide
  rw [h]
  simp [add_assoc]

lemma slack (s : Shock) : 0 < 1 - e s false - e s true := by cases s <;> norm_num [e]

def E : Economy Bool Shock where
  beta := 4/5
  beta_pos := by norm_num
  beta_lt_one := by norm_num
  gamma := fun _ => 3
  gamma_pos := by intro; norm_num
  taste := fun i s => if i then κ s else κ s * u s ^ 3
  taste_pos := by intro i s; cases i <;> cases s <;> norm_num [κ, u]
  floor := fun i s => e s i
  floor_pos := by intro i s; cases i <;> cases s <;> norm_num [e]
  pledgeable := fun i s => if i then 1 - e s false - e s true else 0
  pledgeable_nonneg := by intro i s; cases i; exact le_rfl; exact (slack s).le
  pledgeable_sum_pos := by intro s; rw [Fintype.sum_bool]; simpa using slack s
  transition := P
  transition_nonneg := by intro s t; cases s <;> cases t <;> norm_num [P]
  transition_sum := by intro s; rw [sum_shock]; cases s <;> norm_num [P]

lemma resources (s : Shock) : E.resources s = 1 := by
  simp [Economy.resources, Economy.endowment, E, Fintype.sum_bool]

def C (s : Shock) (x : ℝ) (i : Bool) : ℝ :=
  if i then 1 / (1 + u s * x) else u s * x / (1 + u s * x)

def m (s : Shock) (x : ℝ) : ℝ := κ s * (1 + u s * x) ^ 3

/-- Both spot surpluses measured at the marginal utility of household two. -/
def A (s : Shock) (x : ℝ) : ℝ :=
  κ s * (1 + u s * x) ^ 2 * (u s * x - e s false * (1 + u s * x))
def B (s : Shock) (x : ℝ) : ℝ :=
  κ s * (1 + u s * x) ^ 2 * (1 - e s true * (1 + u s * x))

def R (x : ℝ) := A a x + 39/10 * A c x
def S (x : ℝ) := B a x + 39/10 * B c x

def F (x y : ℝ) := R x / x^3 + A b y / (50 * y^3)
def G (x y : ℝ) := B b y + 4/5 * S x

lemma u_pos (s : Shock) : 0 < u s := by cases s <;> norm_num [u]
lemma κ_pos (s : Shock) : 0 < κ s := by cases s <;> norm_num [κ]
lemma e_pos (s : Shock) (i : Bool) : 0 < e s i := E.floor_pos i s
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
lemma A_eq (s : Shock) {x : ℝ} (hx : 0 < x) :
    A s x = m s x * (C s x false - e s false) := by
  have h := (add_pos one_pos (mul_pos (u_pos s) hx)).ne'
  simp only [A,m,C, Bool.false_eq_true, if_false]
  field_simp
  ring
lemma B_eq (s : Shock) {x : ℝ} (hx : 0 < x) :
    B s x = m s x * (C s x true - e s true) := by
  have h := (add_pos one_pos (mul_pos (u_pos s) hx)).ne'
  simp only [B,m,C, if_true]
  field_simp
  ring
lemma A_le (s : Shock) {x : ℝ} (hx : 0 < x) : A s x ≤ m s x := by
  have h := C_sum s hx
  rw [Fintype.sum_bool] at h
  rw [A_eq s hx]
  exact mul_le_of_le_one_right (m_pos s hx).le (by linarith [C_pos s hx true, e_pos s false])
lemma B_le (s : Shock) {x : ℝ} (hx : 0 < x) : B s x ≤ m s x := by
  have h := C_sum s hx
  rw [Fintype.sum_bool] at h
  rw [B_eq s hx]
  exact mul_le_of_le_one_right (m_pos s hx).le (by linarith [C_pos s hx false, e_pos s true])

lemma static (s : Shock) {x : ℝ} (hx : 0 < x) (i : Bool) :
    E.taste i s * (C s x i) ^ (-E.gamma i) =
      m s x / (if i then 1 else x^3) := by
  rw [show E.gamma i = 3 from rfl, Real.rpow_neg (C_pos s hx i).le,
    show (3:ℝ) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h := (u_pos s).ne'
  have h' := (add_pos one_pos (mul_pos (u_pos s) hx)).ne'
  cases i <;> simp only [E,C,m,if_true,if_false,Bool.false_eq_true] <;>
    field_simp [hx.ne'] <;> ring

lemma A_c_pos {x : ℝ} (hx : 94/100 ≤ x) : 0 < A c x := by
  unfold A
  apply mul_pos (mul_pos (κ_pos _) (pow_pos (add_pos one_pos (mul_pos (u_pos _) (by linarith))) _))
  norm_num [e,u]
  linarith
lemma B_c_pos {x : ℝ} (hx : 94/100 ≤ x) (hu : x ≤ 6) : 0 < B c x := by
  unfold B
  apply mul_pos (mul_pos (κ_pos _) (pow_pos (add_pos one_pos (mul_pos (u_pos _) (by linarith))) _))
  norm_num [e,u]
  linarith
lemma B_a_pos {x : ℝ} (hx : 94/100 ≤ x) (hu : x ≤ 6) : 0 < B a x := by
  unfold B
  apply mul_pos (mul_pos (κ_pos _) (pow_pos (add_pos one_pos (mul_pos (u_pos _) (by linarith))) _))
  norm_num [e,u]
  linarith
lemma A_b_pos {y : ℝ} (hy : 19/20 ≤ y) : 0 < A b y := by
  unfold A
  apply mul_pos (mul_pos (κ_pos _) (pow_pos (add_pos one_pos (mul_pos (u_pos _) (by linarith))) _))
  norm_num [e,u]
  linarith

end MarkovEquilibrium.Revision.Mixed
