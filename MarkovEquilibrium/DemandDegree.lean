import MarkovEquilibrium.DegreeDefinitions
import MarkovEquilibrium.DemandBounds

/-!
# Lemma 4, finite inner market degree

Use log prices directly. The excess-supply map is homotopic to the identity
with all zeros in a common compact box. This is proved here unconditionally
for every vector of positive risk aversions.
The general degree construction is in `DegreeConstruction`, and
`FiniteDegree` applies it to this homotopy.
-/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace MarkovEquilibrium.FinitePrimitives
open Model
variable {H N : Type*} [Fintype H] [Fintype N]

def expPrice (y : N → ℝ) : PriceDomain N := ⟨fun n => Real.exp (y n), fun _ => Real.exp_pos _⟩

def logResidual (M : FiniteEconomy H N) (y : N → ℝ) (n : N) : ℝ :=
  M.resources n - ∑ h, demand M (expPrice y) h n

theorem logResidual_continuous (M : FiniteEconomy H N) : Continuous (logResidual M) := by
  have he : Continuous (expPrice (N := N)) := by
    apply Continuous.subtype_mk
    exact continuous_pi fun n => Real.continuous_exp.comp (continuous_apply n)
  apply continuous_pi
  intro n
  exact continuous_const.sub (continuous_finset_sum _ fun h _ =>
    (continuous_apply n).comp ((continuous_apply h).comp ((demand_continuous M).comp he)))

theorem logResidual_zero_iff (M : FiniteEconomy H N) (y : N → ℝ) :
    logResidual M y = 0 ↔ ∃ c, IsFiniteClearing M (expPrice y).val c := by
  refine ⟨fun hz => ⟨_, (expPrice y).property, demand_optimal M _, ?_⟩, ?_⟩
  · exact fun n => (sub_eq_zero.mp (congrFun hz n : logResidual M y n = 0)).symm
  · rintro ⟨c, _, hc, hclear⟩
    have he : c = demand M (expPrice y) := funext fun h =>
      (((finite_demand_from_primitives M).2 (expPrice y)).2.2.1 h _).mp (hc h)
    subst c
    ext n
    exact sub_eq_zero.mpr (hclear n).symm

private lemma blend_neg {x y t : ℝ} (hx : x < 0) (hy : y < 0) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1 - t) * x + t * y < 0 := by
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]
    simpa
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hx.le)
    (mul_neg_of_pos_of_neg h hy)

private lemma log_radial_bound (y : N → ℝ) (hs : ∑ n, Real.exp (y n) * y n ≤ 0) (n : N) :
    y n ≤ (Fintype.card N : ℝ) := by
  have hlo (i : N) : 0 ≤ Real.exp (y i) * y i + 1 := by
    have h := Real.add_one_le_exp (-y i)
    rw [Real.exp_neg] at h
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (y i)).le
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at h'
    linarith [Real.exp_pos (y i)]
  have hsingle := Finset.single_le_sum (f := fun i => Real.exp (y i) * y i + 1)
    (fun i _ => hlo i) (Finset.mem_univ n)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hsingle
  have he : y n ≤ Real.exp (y n) * y n := by
    rcases le_total 0 (y n) with h | h
    · exact le_mul_of_one_le_left h (by linarith [Real.add_one_le_exp (y n)])
    · exact le_mul_of_le_one_left h (Real.exp_le_one_iff.mpr h)
  linarith

/-- The economic part of the index calculation. No degree-theoretic input. -/
theorem finite_degree_homotopy (M : FiniteEconomy H N) :
    CompactZeroHomotopy (logResidual M) id := by
  let hom : ℝ × (N → ℝ) → N → ℝ := fun w n =>
    (1 - w.1) * logResidual M w.2 n + w.1 * w.2 n
  refine ⟨hom, ?_, ?_, ?_, ?_⟩
  · exact continuous_pi fun n => ((continuous_const.sub continuous_fst).mul
      ((continuous_apply n).comp ((logResidual_continuous M).comp continuous_snd))).add
        (continuous_fst.mul ((continuous_apply n).comp continuous_snd))
  · intro y
    ext n
    simp [hom]
  · intro y
    ext n
    simp [hom]
  letI : Nonempty H := M.households_nonempty
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image Finset.univ M.mu Finset.univ_nonempty
  let L := M.mu j
  have hL := M.mu_pos j
  have hμL (h : H) : L ≤ M.mu h := hmin h (Finset.mem_univ _)
  let D n := M.resources n - ∑ h, M.floor h n
  let δ n := D n / (2 * (Fintype.card H : ℝ))
  let lo n := min (1/2 : ℝ) (M.a j n * M.resources n ^ (-M.gamma j) / L / 2)
  have hcard : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have hδ (n : N) : 0 < δ n := div_pos (M.slack_pos n) (by positivity)
  have hlo (n : N) : 0 < lo n :=
    lt_min (by norm_num) (half_pos (div_pos (mul_pos (M.a_pos j n)
      (Real.rpow_pos_of_pos (finite_resources_pos M n) _)) hL))
  let C h n := (M.a h n * δ n ^ (-M.gamma h) / L) *
    ((lo n * L / M.a h n) ^ ((-M.gamma h)⁻¹))
  let K := ∑ h, ∑ n, C h n
  let hi n := max (Fintype.card N : ℝ) (2 * K / D n)
  refine ⟨Set.Icc (fun n => Real.log (lo n)) hi, isCompact_Icc, ?_⟩
  intro t ht y hz
  let p := expPrice y
  let c := demand M p
  obtain ⟨nu, hk⟩ := demand_has_kkt M p
  have hp (n : N) : lo n ≤ p.val n := by
    by_contra! h
    have hneg : y n < 0 := by
      apply Real.exp_lt_one_iff.mp
      exact h.trans_le ((min_le_left _ _).trans (by norm_num))
    have hres : logResidual M y n < 0 := by
      by_contra! hcle
      have hm := marginal_price_lower M hk j n (sub_nonneg.mp hcle)
      have hcontr : M.a j n * M.resources n ^ (-M.gamma j) / L ≤ p.val n :=
        (div_le_iff₀ hL).mpr hm
      have hmin' : lo n ≤ M.a j n * M.resources n ^ (-M.gamma j) / L / 2 := min_le_right _ _
      linarith [hlo n]
    exact (blend_neg hres hneg ht).ne (congrFun hz n)
  refine ⟨fun n => (Real.log_le_iff_le_exp (hlo n)).mpr (hp n), ?_⟩
  rcases le_or_gt (∑ n, p.val n * y n) 0 with hs | hs
  · exact fun n => (log_radial_bound y hs n).trans (le_max_left _ _)
  have hr : ∑ n, p.val n * (M.resources n - ∑ h, c h n) ≤ 0 := by
    by_contra! hr
    have hz' : (1 - t) * (∑ n, p.val n * (M.resources n - ∑ h, c h n)) +
        t * (∑ n, p.val n * y n) = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro n _
      have he : (1 - t) * (M.resources n - ∑ h, c h n) + t * y n = 0 := congrFun hz n
      linear_combination p.val n * he
    linarith [blend_neg (neg_neg_of_pos hr) (neg_neg_of_pos hs) ht]
  have hbound : (∑ n, p.val n * D n) ≤ (∑ h, ∑ n, (p.val n * δ n + C h n)) := by
    calc
      _ ≤ ∑ n, ∑ h, p.val n * (c h n - M.floor h n) := by
        apply sub_nonpos.mp
        rw [← Finset.sum_sub_distrib]
        refine le_trans ?_ hr
        apply Finset.sum_le_sum
        intro n _
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        unfold D
        exact le_of_eq (by ring)
      _ = ∑ h, ∑ n, p.val n * (c h n - M.floor h n) := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun h _ => net_cost_bound M lo δ L hlo hδ hL hk hp hμL h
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
  intro n
  have hsingle : p.val n * D n ≤ ∑ i, p.val i * D i :=
    Finset.single_le_sum (f := fun i => p.val i * D i)
      (fun i _ => mul_nonneg (p.property i).le (M.slack_pos i).le) (Finset.mem_univ n)
  have hle : p.val n ≤ 2 * K / D n :=
    (le_div_iff₀ (M.slack_pos n)).mpr (by unfold D at *; linarith)
  have hy : y n ≤ p.val n := by
    change y n ≤ Real.exp (y n)
    linarith [Real.add_one_le_exp (y n)]
  exact (hy.trans hle).trans (le_max_right _ _)


theorem logResidual_compact_zeros (M : FiniteEconomy H N) :
    IsCompact {y | logResidual M y = 0} := by
  obtain ⟨hom, _, h0, _, K, hK, hsub⟩ := finite_degree_homotopy M
  exact hK.of_isClosed_subset (isClosed_eq (logResidual_continuous M) continuous_const)
    (fun y hy => hsub 0 (by simp) y ((h0 y).trans hy))

end MarkovEquilibrium.FinitePrimitives
