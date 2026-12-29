import MarkovEquilibrium.Revision.SevenRun

/-! Appendix B.3, Step 1. State-dependent rational wealth bounds. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven
open Shock Set Filter
open scoped Topology
set_option maxHeartbeats 2000000

def K : Shock → ℝ
  | e | f => 10^54
  | g => 10^33
  | _ => 10^23

def cap : Shock → ℝ
  | e => 1
  | f => 5*10^52
  | g => 2*10^32
  | _ => 10^21

lemma cap_mem (s : Shock) : cap s + 9/10 * ∑ t, P s t * K t ≤ K s := by
  rw [sum_shock]
  cases s <;> norm_num [cap,K,P]

lemma cap₁ (s : Shock) : κ s * u s ^3 / (floor v₀ s false)^2 ≤ cap s := by
  cases s <;> norm_num [κ,u,floor,v₀,cap]

lemma cap₂ (s : Shock) : κ s / (floor 0 s true)^2 ≤ cap s := by
  cases s <;> norm_num [κ,floor,cap]

lemma utility_cap {y t v : ℝ} (ht : 0 < t) (hv : 0 < v) (hy : 0 < y) :
    t/y^3 * (y-v) ≤ t/v^2 := by
  rcases le_total y v with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)).trans
      (by positivity)
  calc
    _ ≤ t/y^3*y := mul_le_mul_of_nonneg_left (sub_le_self _ hv.le) (by positivity)
    _ = t/y^2 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left ht.le (by positivity) (pow_le_pow_left₀ hv.le h _)

lemma A_cap (s : Shock) {x : ℝ} (hx : 0 < x) : A s x v₀ ≤ cap s := by
  have hu := u_pos s
  have hy := C_pos s hx false
  have hf : 0 < floor v₀ s false := by cases s <;> norm_num [floor,v₀]
  have he : m s x / x^3 = κ s * u s ^3 / (C s x false)^3 := by
    simp only [m,C,Bool.false_eq_true,if_false]
    field_simp; ring
  rw [A,he]
  exact (utility_cap (by have := κ_pos s; positivity) hf hy).trans (cap₁ s)

lemma B_cap (s : Shock) {x : ℝ} (hx : 0 < x) : B s x ≤ cap s := by
  have hu := u_pos s
  have hy := C_pos s hx true
  have hf : 0 < floor 0 s true := by cases s <;> norm_num [floor]
  have he : m s x = κ s / (C s x true)^3 := by
    simp only [m,C,if_true]
    field_simp
  rw [B,he]
  exact (utility_cap (κ_pos s) hf hy).trans (cap₂ s)

/-- Replacing an excess bound by its discounted value forces the excess to vanish. -/
lemma discount {ι : Type*} (D : Set ι) (V : ι → ℝ)
    (b : ∃ b, ∀ i ∈ D, V i ≤ b)
    (imp : ∀ b : ℝ, 0 ≤ b → (∀ i ∈ D, V i ≤ b) → ∀ i ∈ D, V i ≤ 9/10*b) :
    ∀ i ∈ D, V i ≤ 0 := by
  obtain ⟨B,hB⟩ := b
  have hn (n : ℕ) : ∀ i ∈ D, V i ≤ (9/10)^n * |B| := by
    induction n with
    | zero => simpa using (show ∀ i ∈ D, V i ≤ |B| from fun i hi => (hB i hi).trans (le_abs_self _))
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact imp _ (by positivity) ih
  intro i hi
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 9/10 by norm_num)
    (by norm_num)).mul_const |B|
  rw [zero_mul] at ht
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall fun n => hn _ _ hi)

end MarkovEquilibrium.Revision.Seven
