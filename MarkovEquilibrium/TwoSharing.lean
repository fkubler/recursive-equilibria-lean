import MarkovEquilibrium.TwoAcyclic
import MarkovEquilibrium.TwoCriterion

/-!
Two-household CRRA flows from primitives. This module derives the hypotheses
of the acyclic selection theorem from arbitrary positive exponents, tastes,
nonpledgeable endowments and aggregate pledgeable resources.
-/
noncomputable section
namespace MarkovEquilibrium.TwoSharing
open Set Real Filter TwoCriterion TwoAcyclic
open scoped Topology
variable {S : Type*}

/-- Parameters for two-household sharing. The distribution of aggregate
pledgeable endowment is immaterial for the selected bands. -/
structure Economy (S : Type*) where
  γ₁ : ℝ
  γ₂ : ℝ
  e₁ : S → ℝ
  e₂ : S → ℝ
  E : S → ℝ
  θ₁ : S → ℝ
  θ₂ : S → ℝ
  β : ℝ
  P : S → S → ℝ
  hg₁ : 0 < γ₁
  hg₂ : 0 < γ₂
  ht₁ : ∀ s, 0 < θ₁ s
  ht₂ : ∀ s, 0 < θ₂ s
  he₁ : ∀ s, 0 < e₁ s
  he₂ : ∀ s, 0 < e₂ s
  slack : ∀ s, e₁ s + e₂ s < E s
  hβ : 0 < β
  hβ' : β < 1
  hp : ∀ s t, 0 ≤ P s t

lemma unbounded_flow {γ θ e : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) (he : 0 < e) (M : ℝ) :
    ∃ c ∈ Ioo 0 e, θ*c^(-γ)*(c-e) < M := by
  let A := θ * (e/2)/(|M|+1)
  have hA : 0 < A := by unfold A; positivity
  let B := A^(γ⁻¹)
  have hB := Real.rpow_pos_of_pos hA γ⁻¹
  let c := min B (e/2)
  have hc : 0 < c := lt_min hB (by linarith)
  have hce : c ≤ e/2 := min_le_right _ _
  have hpow : c^γ ≤ A := calc
    _ ≤ B^γ := Real.rpow_le_rpow hc.le (min_le_left _ _) hγ.le
    _ = A := by rw [show B = A^(γ⁻¹) by rfl, ← Real.rpow_mul hA.le, inv_mul_cancel₀ hγ.ne',
      Real.rpow_one]
  have hcp := Real.rpow_pos_of_pos hc γ
  have hθe : c^γ*(|M|+1) ≤ θ*(e/2) := (le_div_iff₀ (by positivity : 0 < |M|+1)).mp hpow
  refine ⟨c, ⟨hc,by linarith⟩, ?_⟩
  rw [Real.rpow_neg hc.le]
  calc
    _ = θ * (c-e) / c^γ := by rw [div_eq_mul_inv]; ring
    _ < -|M| := (div_lt_iff₀ hcp).mpr (by nlinarith [mul_le_mul_of_nonneg_left hce hθ.le])
    _ ≤ M := neg_abs_le _

namespace Economy
variable (d : Economy S)
lemma hE (s : S) : 0 < d.E s := (add_pos (d.he₁ s) (d.he₂ s)).trans (d.slack s)

def κ (s : S) (x : ℝ) :=
  d.γ₁ * log x - d.γ₂ * log (d.E s - x) - log (d.θ₁ s / d.θ₂ s)

theorem strict_κ (s : S) : StrictMonoOn (d.κ s) (Ioo (0:ℝ) (d.E s)) := by
  intro x hx y hy hxy
  exact sub_lt_sub_right (sub_lt_sub
    (mul_lt_mul_of_pos_left (log_lt_log hx.1 hxy) d.hg₁)
    (mul_lt_mul_of_pos_left (log_lt_log (sub_pos.mpr hy.2) (sub_lt_sub_left hxy _)) d.hg₂)) _

theorem sharing (s : S) (k : ℝ) :
    ∃! x ∈ Ioo (0:ℝ) (d.E s), d.κ s x = k := by
  have a := one_div_pos.mpr d.hg₁
  have b := one_div_pos.mpr d.hg₂
  obtain ⟨z,⟨hz,he⟩,_⟩ := exists_static_point a b
    (k + log (d.θ₁ s / d.θ₂ s) - (d.γ₁-d.γ₂)*log (d.E s))
  let x := left (1/d.γ₁) (1/d.γ₂) z
  let y := right (1/d.γ₁) (1/d.γ₂) z
  have hx : 0 < x := left_pos a b hz
  have hy : 0 < y := right_pos a b hz
  have hu : x+y = 1 := by
    unfold x y left right
    rw [← add_div]
    exact div_self (den_pos a b hz).ne'
  have hi : d.E s - d.E s * x = d.E s * y := by
    linear_combination -(d.E s)*hu
  have hint : d.E s * x ∈ Ioo (0:ℝ) (d.E s) :=
    ⟨mul_pos (d.hE s) hx, sub_pos.mp (hi.symm ▸ mul_pos (d.hE s) hy)⟩
  have hc : d.κ s (d.E s * x) = k := by
    rw [κ,hi,log_mul (d.hE s).ne' hx.ne', log_mul (d.hE s).ne' hy.ne']
    change log x / (1/d.γ₁) - log y / (1/d.γ₂) = _ at he
    rw [one_div,one_div,div_inv_eq_mul,div_inv_eq_mul] at he
    linarith only [he]
  exact ⟨_,⟨hint,hc⟩,fun _ h => (d.strict_κ s).injOn h.1 hint (h.2.trans hc.symm)⟩

def c₁ (s : S) (k : ℝ) := (d.sharing s k).exists.choose
def c₂ (s : S) (k : ℝ) := d.E s - d.c₁ s k
def m₁ (s : S) (k : ℝ) := d.θ₁ s * (d.c₁ s k)^(-d.γ₁)
def m₂ (s : S) (k : ℝ) := d.θ₂ s * (d.c₂ s k)^(-d.γ₂)
def g₁ (s : S) (k : ℝ) := d.m₁ s k * (d.c₁ s k - d.e₁ s)
def g₂ (s : S) (k : ℝ) := d.m₂ s k * (d.c₂ s k - d.e₂ s)

lemma mem (s : S) (k : ℝ) : d.c₁ s k ∈ Ioo (0:ℝ) (d.E s) := (d.sharing s k).exists.choose_spec.1
lemma pos₁ (s : S) (k : ℝ) : 0 < d.c₁ s k := (d.mem s k).1
lemma pos₂ (s : S) (k : ℝ) : 0 < d.c₂ s k := sub_pos.mpr (d.mem s k).2
lemma clear (s : S) (k : ℝ) : d.c₁ s k + d.c₂ s k = d.E s := by unfold c₂; ring
lemma mu₁ (s : S) (k : ℝ) : 0 < d.m₁ s k :=
  mul_pos (d.ht₁ _) (Real.rpow_pos_of_pos (d.pos₁ _ _) _)
lemma mu₂ (s : S) (k : ℝ) : 0 < d.m₂ s k :=
  mul_pos (d.ht₂ _) (Real.rpow_pos_of_pos (d.pos₂ _ _) _)
lemma κ_c (s : S) (k : ℝ) : d.κ s (d.c₁ s k) = k := (d.sharing s k).exists.choose_spec.2
lemma c_κ (s : S) {x : ℝ} (h : x ∈ Ioo (0:ℝ) (d.E s)) : d.c₁ s (d.κ s x) = x :=
  (d.strict_κ s).injOn (d.mem s _) h (d.κ_c _ _)

theorem strict_c (s : S) : StrictMono (d.c₁ s) := by
  intro x y h
  exact ((d.strict_κ s).lt_iff_lt (d.mem s x) (d.mem s y)).mp (by rw [d.κ_c, d.κ_c]; exact h)

theorem cont₁ (s : S) : Continuous (d.c₁ s) := by
  rw [continuous_iff_continuousAt]
  intro k
  apply tendsto_order.mpr
  constructor
  · intro x hx
    by_cases h : x ≤ 0
    · exact Eventually.of_forall fun y => h.trans_lt (d.pos₁ s y)
    have hi : x ∈ Ioo (0:ℝ) (d.E s) := ⟨lt_of_not_ge h,hx.trans (d.mem s k).2⟩
    have hl := (d.strict_κ s) hi (d.mem s k) hx
    rw [d.κ_c] at hl
    filter_upwards [Ioi_mem_nhds hl] with y hy
    simpa [d.c_κ s hi] using d.strict_c s (show d.κ s x < y from hy)
  · intro x hx
    by_cases h : d.E s ≤ x
    · exact Eventually.of_forall fun y => (d.mem s y).2.trans_le h
    have hi : x ∈ Ioo (0:ℝ) (d.E s) := ⟨(d.pos₁ s k).trans hx,lt_of_not_ge h⟩
    have hl := (d.strict_κ s) (d.mem s k) hi hx
    rw [d.κ_c] at hl
    filter_upwards [Iio_mem_nhds hl] with y hy
    simpa [d.c_κ s hi] using d.strict_c s (show y < d.κ s x from hy)

theorem cont₂ (s : S) : Continuous (d.c₂ s) := continuous_const.sub (d.cont₁ s)
theorem cont_g₁ (s : S) : Continuous (d.g₁ s) :=
  (continuous_const.mul ((d.cont₁ s).rpow_const fun k => Or.inl (d.pos₁ s k).ne')).mul
    ((d.cont₁ s).sub continuous_const)
theorem cont_g₂ (s : S) : Continuous (d.g₂ s) :=
  (continuous_const.mul ((d.cont₂ s).rpow_const fun k => Or.inl (d.pos₂ s k).ne')).mul
    ((d.cont₂ s).sub continuous_const)

def data : Data S where
  β := d.β
  pos := d.hβ
  lt := d.hβ'
  P := d.P
  nonneg := d.hp
  g₁ := d.g₁
  g₂ := d.g₂
  cont₁ := d.cont_g₁
  cont₂ := d.cont_g₂
  short₁ := by
    intro s M
    obtain ⟨x,hx,h⟩ := unbounded_flow d.hg₁ (d.ht₁ s) (d.he₁ s) M
    have hi : x ∈ Ioo (0:ℝ) (d.E s) := ⟨hx.1, by linarith [hx.2,d.slack s,d.he₂ s]⟩
    exact ⟨d.κ s x, by rw [g₁,m₁,d.c_κ s hi]; exact h⟩
  short₂ := by
    intro s M
    obtain ⟨x,hx,h⟩ := unbounded_flow d.hg₂ (d.ht₂ s) (d.he₂ s) M
    have hi : d.E s - x ∈ Ioo (0:ℝ) (d.E s) :=
      ⟨by linarith [hx.2,d.slack s,d.he₁ s],by linarith [hx.1]⟩
    exact ⟨d.κ s (d.E s - x), by rw [g₂,m₂,c₂,d.c_κ s hi,sub_sub_cancel]; exact h⟩
  signs := by
    intro s
    have hi : d.e₁ s ∈ Ioo (0:ℝ) (d.E s) := ⟨d.he₁ s, by linarith [d.slack s,d.he₂ s]⟩
    have hj : d.E s - d.e₂ s ∈ Ioo (0:ℝ) (d.E s) :=
      ⟨by linarith [d.slack s,d.he₁ s],by linarith [d.he₂ s]⟩
    refine ⟨_, _, (d.strict_κ s) hi hj (by linarith [d.slack s]), ?_, ?_⟩
    · intro k hk
      have h := d.strict_c s hk
      rw [d.c_κ s hi] at h
      exact mul_pos (d.mu₁ _ _) (sub_pos.mpr h)
    · intro k hk
      have h := d.strict_c s hk
      rw [d.c_κ s hj] at h
      apply mul_pos (d.mu₂ _ _)
      unfold c₂
      linarith

/-- The stationary continuation equations of Theorem 3 from CRRA primitives.
The two consumption policies at every shock are jointly selected. -/
theorem acyclic_selection [Fintype S] {rank : S → ℕ} (h : d.data.Ranked rank) :
    ∃ H : S → Band, (∀ s, d.data.Solves s H) ∧
      ∀ s, Continuous (d.c₁ s ∘ (H s).L) ∧ Continuous (d.c₂ s ∘ (H s).L) :=
  let ⟨H,hH⟩ := d.data.stationary_bands h
  ⟨H,hH,fun s => ⟨(d.cont₁ s).comp (H s).continuous, (d.cont₂ s).comp (H s).continuous⟩⟩

end Economy
end MarkovEquilibrium.TwoSharing
