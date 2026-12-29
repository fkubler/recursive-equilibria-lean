import MarkovEquilibrium.DemandLemmas

/-!
# Lemma 2, uniform compact price box

We work in prices rather than square roots. At a box variational solution,
the lower demand bound forces weak excess demand everywhere. The entire
value of net demand comes from the free blocks, by summation by parts.
A bound on that expenditure precludes any upper face.
-/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace MarkovEquilibrium.FinitePrimitives
open Model
variable {H N : Type*} [Fintype H] [Fintype N]

theorem finite_resources_pos (M : FiniteEconomy H N) (n : N) : 0 < M.resources n :=
  lt_of_le_of_lt (Finset.sum_nonneg fun h _ => M.floor_nonneg h n) (sub_pos.mp (M.slack_pos n))

theorem marginal_upper (M : FiniteEconomy H N) {p : N → ℝ} {c nu : H → N → ℝ}
    (hk : FiniteKKT M p c nu) (h : H) (n : N) :
    effectiveQ M nu h n ≤ M.mu h := by
  unfold effectiveQ
  apply sub_le_self
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact hk.2.2.2.1 h i
  · exact le_rfl

theorem marginal_price_lower (M : FiniteEconomy H N) {p : N → ℝ} {c nu : H → N → ℝ}
    (hk : FiniteKKT M p c nu) (h : H) (n : N)
    (hclear : ∑ j, c j n ≤ M.resources n) :
    M.a h n * M.resources n ^ (-M.gamma h) ≤ p n * M.mu h := by
  have hle : c h n ≤ M.resources n :=
    (Finset.single_le_sum (f := fun j => c j n)
      (fun j _ => (hk.2.1 j n).le) (Finset.mem_univ h)).trans hclear
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hk.2.1 h n)
    hle (neg_nonpos.mpr (M.gamma_pos h).le)) (M.a_pos h n).le).trans
      ((hk.2.2.2.2.2.1 h n).le.trans
        (mul_le_mul_of_nonneg_left (marginal_upper M hk h n) (hk.1 n).le))

private theorem free_value_bound {a g c p δ ℓ L μ : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hc : 0 < c) (hδ : 0 < δ) (hℓ : 0 < ℓ)
    (hL : 0 < L) (hp : ℓ ≤ p) (hμ : L ≤ μ)
    (he : a * c ^ (-g) = p * μ) :
    p * c ≤ p * δ + (a * δ ^ (-g) / L) * ((ℓ * L / a) ^ ((-g)⁻¹)) := by
  have hp' := hℓ.trans_le hp
  have hm := hL.trans_le hμ
  have hR := Real.rpow_pos_of_pos (div_pos (mul_pos hℓ hL) ha) ((-g)⁻¹)
  have hS := div_pos (mul_pos ha (Real.rpow_pos_of_pos hδ (-g))) hL
  rcases le_total c δ with h | h
  · exact (mul_le_mul_of_nonneg_left h hp'.le).trans
      (le_add_of_nonneg_right (mul_pos hS hR).le)
  have hs : p ≤ a * δ ^ (-g) / L := by
    apply (le_div_iff₀ hL).mpr
    exact (mul_le_mul_of_nonneg_left hμ hp'.le).trans (he.ge.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ h
        (neg_nonpos.mpr hg.le)) ha.le))
  have hr : c ≤ (ℓ * L / a) ^ ((-g)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_neg hc (by positivity) (neg_neg_of_pos hg)).mpr
    apply (div_le_iff₀ ha).mpr
    rw [mul_comm _ a, he]
    exact mul_le_mul hp hμ hL.le hp'.le
  exact (mul_le_mul hs hr hc.le hS.le).trans (le_add_of_nonneg_left (mul_pos hp' hδ).le)

/-- KKT net expenditures can be bounded using only free demands, because
every bound block contributes zero. -/
theorem net_cost_bound (M : FiniteEconomy H N) (ℓ δ : N → ℝ) (L : ℝ)
    (hℓ : ∀ n, 0 < ℓ n) (hδ : ∀ n, 0 < δ n) (hL : 0 < L)
    {p : N → ℝ} {c nu : H → N → ℝ}
    (hk : FiniteKKT M p c nu) (hp : ∀ n, ℓ n ≤ p n) (hμ : ∀ h, L ≤ M.mu h) (h : H) :
    (∑ n, p n * (c h n - M.floor h n)) ≤
      ∑ n, (p n * δ n + (M.a h n * δ n ^ (-M.gamma h) / L) *
        ((ℓ n * L / M.a h n) ^ ((-M.gamma h)⁻¹))) := by
  have hf := transformed_budget_identity M p c nu hk h
    (fun q => if q = M.mu h then 1 else 0)
  rw [if_pos rfl, one_mul] at hf
  rw [← hf]
  apply Finset.sum_le_sum
  intro n _
  split_ifs with hq
  · rw [one_mul]
    have he := hk.2.2.2.2.2.1 h n
    rw [hq] at he
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (M.floor_nonneg h n)) (hk.1 n).le).trans
      (free_value_bound (M.a_pos h n) (M.gamma_pos h) (hk.2.1 h n)
        (hδ n) (hℓ n) hL (hp n) (hμ h) he)
  · rw [zero_mul]
    have ha := M.a_pos h n
    have hd := hδ n
    have hl := hℓ n
    have hp' := hk.1 n
    positivity

/-- The coordinate inequalities of a variational inequality on a rectangle. -/
def BoxSigns (lo hi p residual : N → ℝ) : Prop :=
  ∀ n, (lo n < p n → residual n ≤ 0) ∧ (p n < hi n → 0 ≤ residual n)

/-- The box can be chosen at once for all marginal values in a compact
positive interval. The conclusion is clearing of the actual demands. -/
theorem uniform_clearing_box_bounds (M : FiniteEconomy H N) (L U : ℝ)
    (hL : 0 < L) (hU : 0 < U) :
    ∃ lo hi : N → ℝ, (∀ n, 0 < lo n) ∧ (∀ n, lo n < hi n) ∧
      ∀ μ : PriceDomain H, (∀ h, L ≤ μ.val h) → (∀ h, μ.val h ≤ U) →
      ∀ p : PriceDomain N,
      BoxSigns lo hi p.val (fun n => M.resources n - ∑ h, demand (withMu M μ) p h n) →
      IsFiniteClearing (withMu M μ) p.val (demand (withMu M μ) p) ∧
        (∀ n, lo n < p.val n) ∧ ∀ n, p.val n < hi n := by
  letI : Nonempty H := M.households_nonempty
  let j : H := Classical.arbitrary H
  let D n := M.resources n - ∑ h, M.floor h n
  let δ n := D n / (2 * (Fintype.card H : ℝ))
  let lo n := M.a j n * M.resources n ^ (-M.gamma j) / U / 2
  have hcard : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have hδ (n : N) : 0 < δ n := div_pos (M.slack_pos n) (by positivity)
  have hlo (n : N) : 0 < lo n :=
    half_pos (div_pos (mul_pos (M.a_pos j n) (Real.rpow_pos_of_pos (finite_resources_pos M n) _)) hU)
  let C h n := (M.a h n * δ n ^ (-M.gamma h) / L) *
    ((lo n * L / M.a h n) ^ ((-M.gamma h)⁻¹))
  let K := ∑ h, ∑ n, C h n
  have hK : 0 ≤ K := by
    apply Finset.sum_nonneg
    intro h _
    apply Finset.sum_nonneg
    intro n _
    have ha := M.a_pos h n
    have hd := hδ n
    have hl := hlo n
    dsimp only [C]
    positivity
  let hi n := lo n + 1 + 2 * K / D n
  have hhi (n : N) : lo n < hi n := by
    have h := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK) (M.slack_pos n).le
    dsimp only [hi, D]
    linarith
  refine ⟨lo, hi, hlo, hhi, ?_⟩
  intro μ hμL hμU p hsign
  let c := demand (withMu M μ) p
  obtain ⟨nu, hk⟩ := demand_has_kkt (withMu M μ) p
  have hlow (n : N) : lo n < p.val n := by
    by_contra! h
    have hcle : ∑ h, c h n ≤ M.resources n :=
      sub_nonneg.mp ((hsign n).2 (h.trans_lt (hhi n)))
    have hbound : M.a j n * M.resources n ^ (-M.gamma j) ≤ p.val n * μ.val j :=
      marginal_price_lower (withMu M μ) hk j n hcle
    have hcontr : 2 * lo n ≤ p.val n := by
      dsimp only [lo]
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact (div_le_iff₀ hU).mpr (hbound.trans
        (mul_le_mul_of_nonneg_left (hμU j) (p.property n).le))
    linarith [hlo n]
  have hdem (n : N) : M.resources n ≤ ∑ h, c h n :=
    sub_nonpos.mp ((hsign n).1 (hlow n))
  have hbound : (∑ n, p.val n * D n) ≤ (∑ h, ∑ n, (p.val n * δ n + C h n)) := by
    calc
      _ ≤ ∑ n, ∑ h, p.val n * (c h n - M.floor h n) := by
        apply Finset.sum_le_sum
        intro n _
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        exact mul_le_mul_of_nonneg_left (sub_le_sub (hdem n) le_rfl) (p.property n).le
      _ = ∑ h, ∑ n, p.val n * (c h n - M.floor h n) := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun h _ =>
        net_cost_bound (withMu M μ) lo δ L hlo hδ hL hk (fun n => (hlow n).le) hμL h
  have hid : (∑ h, ∑ n, (p.val n * δ n + C h n)) =
      (∑ n, p.val n * D n) / 2 + K := by
    simp only [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, δ]
    field_simp
    ring
  rw [hid] at hbound
  have hupp (n : N) : p.val n < hi n := by
    have hsingle : p.val n * D n ≤ ∑ i, p.val i * D i :=
      Finset.single_le_sum (f := fun i => p.val i * D i)
        (fun i _ => mul_nonneg (p.property i).le (M.slack_pos i).le) (Finset.mem_univ n)
    have hle : p.val n ≤ 2 * K / D n :=
      (le_div_iff₀ (M.slack_pos n)).mpr (by unfold D at *; linarith)
    dsimp only [hi]
    linarith [hlo n]
  refine ⟨⟨p.property, demand_optimal (withMu M μ) p, ?_⟩, hlow, hupp⟩
  intro n
  exact le_antisymm (sub_nonneg.mp ((hsign n).2 (hupp n))) (hdem n)

/-- The box can be chosen at once for all marginal values in a compact
positive interval. The conclusion is clearing of the actual demands. -/
theorem uniform_clearing_box (M : FiniteEconomy H N) (L U : ℝ)
    (hL : 0 < L) (hU : 0 < U) :
    ∃ lo hi : N → ℝ, (∀ n, 0 < lo n) ∧ (∀ n, lo n < hi n) ∧
      ∀ μ : PriceDomain H, (∀ h, L ≤ μ.val h) → (∀ h, μ.val h ≤ U) →
      ∀ p : PriceDomain N, (∀ n, lo n ≤ p.val n) →
      BoxSigns lo hi p.val (fun n => M.resources n - ∑ h, demand (withMu M μ) p h n) →
      IsFiniteClearing (withMu M μ) p.val (demand (withMu M μ) p) := by
  obtain ⟨lo, hi, hl, hr, hbox⟩ := uniform_clearing_box_bounds M L U hL hU
  exact ⟨lo, hi, hl, hr, fun μ hμL hμU p _ hs => (hbox μ hμL hμU p hs).1⟩

end MarkovEquilibrium.FinitePrimitives
