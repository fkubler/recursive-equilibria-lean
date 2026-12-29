import Mathlib

/-!
# Exact absorbing-tail calculations

The generic geometric-budget theorem and the `γ = 3`, `β = 1/2` formulas
are proved here. These are the summability, budget-preservation and
stationarity calculations used by the absorbing extension lemma. They do not
by themselves assert infinite-dimensional household optimality or construct an
entire competitive equilibrium.
-/

noncomputable section

namespace MarkovEquilibrium.Absorbing

/-- Replace a finite payment by a geometric annuity with the same present value.
`HasSum` proves convergence as well as the value of the series. -/
theorem geometric_budget_hasSum {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (v : ℝ) :
    HasSum (fun n : ℕ => β ^ n * ((1 - β) * v)) v := by
  have hne : 1 - β ≠ 0 := ne_of_gt (sub_pos.mpr hβ₁)
  convert (hasSum_geometric_of_lt_one hβ₀ hβ₁).mul_right ((1 - β) * v) using 1
  field_simp [hne]

theorem geometric_budget_tsum {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (v : ℝ) :
    (∑' n : ℕ, β ^ n * ((1 - β) * v)) = v :=
  (geometric_budget_hasSum hβ₀ hβ₁ v).tsum_eq

/-- Terminal resource scaling for `γ = 3` and `β = 1/2`. -/
def scale : ℝ := Real.sqrt 2

theorem scale_positive : 0 < scale := by
  exact Real.sqrt_pos.2 (by norm_num)

theorem scale_sq : scale ^ 2 = 2 := by
  exact Real.sq_sqrt (by norm_num)

theorem scale_cube : scale ^ 3 = 2 * scale := by
  calc
    scale ^ 3 = scale ^ 2 * scale := by ring
    _ = 2 * scale := by rw [scale_sq]

def tailPrice (p : ℝ) (n : ℕ) : ℝ := ((1 : ℝ) / 2) ^ n * p / scale ^ 3

theorem tailPrice_positive {p : ℝ} (hp : 0 < p) (n : ℕ) :
    0 < tailPrice p n := by
  have hK := scale_positive
  unfold tailPrice
  positivity

theorem one_payment_identity (p c e : ℝ) :
    (p / scale ^ 3) * (scale * c - scale * e) = p * (c - e) / 2 := by
  rw [scale_cube]
  have hne := ne_of_gt scale_positive
  field_simp [hne]
  ring

/-- The complete absorbing tail has exactly the finite terminal subtree value. -/
theorem tail_money_hasSum (p c e : ℝ) :
    HasSum (fun n : ℕ => tailPrice p n * (scale * c - scale * e))
      (p * (c - e)) := by
  have hg := geometric_budget_hasSum (β := (1 : ℝ) / 2)
    (by norm_num) (by norm_num) (p * (c - e))
  convert hg using 1
  funext n
  calc
    tailPrice p n * (scale * c - scale * e) =
        ((1 : ℝ) / 2) ^ n *
          ((p / scale ^ 3) * (scale * c - scale * e)) := by
      unfold tailPrice
      ring
    _ = ((1 : ℝ) / 2) ^ n * (p * (c - e) / 2) := by
      rw [one_payment_identity]
    _ = _ := by ring

/-- Wealth at every later absorbing date is a nonnegative geometric multiple
of the original terminal wealth. -/
theorem tail_money_hasSum_from (p c e : ℝ) (m : ℕ) :
    HasSum (fun n : ℕ => tailPrice p (m + n) * (scale * c - scale * e))
      (((1 : ℝ) / 2) ^ m * (p * (c - e))) := by
  convert (tail_money_hasSum p c e).mul_left (((1 : ℝ) / 2) ^ m) using 1
  funext n
  simp only [tailPrice, pow_add]
  ring

theorem tail_wealth_nonnegative {p c e : ℝ} (hp : 0 ≤ p) (hce : e ≤ c) (m : ℕ) :
    0 ≤ ∑' n : ℕ, tailPrice p (m + n) * (scale * c - scale * e) := by
  rw [(tail_money_hasSum_from p c e m).tsum_eq]
  exact mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg hp (sub_nonneg.mpr hce))

/-- The finite CRRA first-order equation remains valid on every tail date. -/
theorem tail_stationarity {a p c q : ℝ} (_hc : 0 < c)
    (hstationarity : a / c ^ 3 = p * q) (n : ℕ) :
    (((1 : ℝ) / 2) ^ n * a) / (scale * c) ^ 3 = tailPrice p n * q := by
  calc
    (((1 : ℝ) / 2) ^ n * a) / (scale * c) ^ 3 =
        (((1 : ℝ) / 2) ^ n / scale ^ 3) * (a / c ^ 3) := by
      rw [mul_pow]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (((1 : ℝ) / 2) ^ n / scale ^ 3) * (p * q) := by rw [hstationarity]
    _ = tailPrice p n * q := by unfold tailPrice; ring

end MarkovEquilibrium.Absorbing
