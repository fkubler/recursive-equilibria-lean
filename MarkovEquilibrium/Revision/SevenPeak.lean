import MarkovEquilibrium.Revision.SevenGradient

/-! A single quadratic determines the turn at the return schedule's peak.
The derivative bound below is uniform, including the short lower interval. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Game.Scalar
open Shock Set
set_option maxHeartbeats 3500000
variable {x y r : ℝ}

def a₂ (s : Shock) := κ s * (3 * floor 0 s false - 2) * (u s)^2
def a₁ (s : Shock) := κ s * (6 * floor 0 s false - 2) * u s
def a₀ (s : Shock) := κ s * (3 * floor 0 s false)
def p₂ := a₂ a + α * a₂ c
def p₁ := a₁ a + α * a₁ c
def p₀ := a₀ a + α * a₀ c
def poly (x : ℝ) := p₂*x^2 + p₁*x + p₀

lemma poly_eq (hx : 0 < x) : φ' x * x^4 = poly x := by
  rw [φ',add_mul,mul_assoc α,A'_eq a hx,A'_eq c hx]
  unfold poly p₂ p₁ p₀ a₂ a₁ a₀
  ring

lemma poly_root : ∃ r ∈ Icc (109/100:ℝ) (111/100), poly r = 0 := by
  have c : Continuous poly := by unfold poly; fun_prop
  apply intermediate_value_Icc (by norm_num : (109/100:ℝ) ≤ 111/100) c.continuousOn
  norm_num [mem_Icc,poly,p₂,p₁,p₀,a₂,a₁,a₀,κ,u,floor,α,P]

lemma shape (hx : lo ≤ x) (hr : 109/100 ≤ r) (pr : poly r = 0) :
    (x < r → φ' x < 0) ∧ (r < x → 0 < φ' x) := by
  have hp : 0 < p₂*(x+r) + p₁ := by
    unfold lo at hx
    norm_num [p₂,p₁,a₂,a₁,κ,u,floor,α,P]
    linarith only [hx,hr]
  have eq : φ' x * x^4 = (x-r)*(p₂*(x+r) + p₁) := by
    rw [poly_eq (pos_lo.trans_le hx)]
    unfold poly at pr ⊢
    linear_combination pr
  have xp := pow_pos (pos_lo.trans_le hx) 4
  constructor
  · intro lt
    apply lt_of_mul_lt_mul_right _ xp.le
    rw [eq,zero_mul]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr lt) hp
  · intro lt
    apply lt_of_mul_lt_mul_right _ xp.le
    rw [eq,zero_mul]
    exact mul_pos (sub_pos.mpr lt) hp

lemma phi_low (hx : x ∈ Icc lo top) : -0.015 ≤ φ' x := by
  have xp := pos_lo.trans_le hx.1
  apply le_of_mul_le_mul_right _ (pow_pos xp 4)
  rw [poly_eq xp]
  have h4 := pow_le_pow_left₀ pos_lo.le hx.1 4
  have h2 := pow_le_pow_left₀ xp.le hx.2 2
  unfold lo at h4
  unfold top at h2
  unfold lo top at hx
  norm_num [poly,p₂,p₁,p₀,a₂,a₁,a₀,κ,u,floor,α,P]
  linarith only [sq_nonneg (x-1),h4,h2,hx.1,hx.2]

lemma phi_diff (hx : x ∈ Icc lo top) (hy : y ∈ Icc lo top) (xy : x ≤ y) :
    -0.015*(y-x) ≤ φ y - φ x :=
  above (f' := φ') (fun _ h => (dφ (pos_lo.trans_le h.1)).hasDerivAt)
    (fun _ h => phi_low h) hx hy xy

lemma phi_bound (x : ℝ) (hx : x ∈ Icc (0.99:ℝ) 1) : φ x - φ 1 ≤ 1 - x := by
  have h := phi_diff (x := x) (y := 1)
    ⟨le_trans (by norm_num [lo]) hx.1,hx.2.trans (by norm_num [top])⟩
    (by norm_num [mem_Icc,lo,top]) hx.2
  linarith only [h,hx.2]

lemma phi_decr (hr : 109/100 ≤ r) (pr : poly r = 0) : StrictAntiOn φ (Icc lo r) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun _ hx => (dφ (pos_lo.trans_le hx.1)).continuousAt.continuousWithinAt
  intro x hx
  rw [interior_Icc] at hx
  rw [(dφ (pos_lo.trans hx.1)).hasDerivAt.deriv]
  exact (shape hx.1.le hr pr).1 hx.2

lemma phi_incr (hr : 109/100 ≤ r) (pr : poly r = 0) : StrictMonoOn φ (Icc r 6) := by
  have h : lo ≤ r := le_trans (by norm_num [lo]) hr
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun _ hx => (dφ (pos_lo.trans_le (h.trans hx.1))).continuousAt.continuousWithinAt
  intro x hx
  rw [interior_Icc] at hx
  have le := h.trans hx.1.le
  rw [(dφ (pos_lo.trans_le le)).hasDerivAt.deriv]
  exact (shape le hr pr).2 hx.1

end MarkovEquilibrium.Revision.Seven.Game.Scalar
