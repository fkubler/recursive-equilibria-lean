import MarkovEquilibrium.PrimitiveBounds
import MarkovEquilibrium.ContinuationAccounting

/-!
## Theorem 1(d), estimates uniform over transition matrices

Compare the two one-step price growth rates. On the side with higher
growth, a positive consumption difference is bounded by the preceding
difference (when the floor is slack), or by future surplus differences
(when it binds). Clearing bounds the opposite differences.
-/
noncomputable section
namespace MarkovEquilibrium.Revision.Impatient
open Model PrimitiveBounds TreeProbability Continuation ContinuationAccounting Set Classical
variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable (M : Economy H S)
def lower (i : H) (s : S) :=
  min (M.floor i s / 2) ((M.floor i s /
    (2 * (2 * surplusCap M i / M.taste i s + 1))) ^ (1 / M.gamma i))

theorem lower_pos (i : H) (s : S) : 0 < lower M i s := by
  have he := M.floor_pos i s
  have ht := M.taste_pos i s
  have hc := surplusCap_pos M i
  unfold lower
  positivity

structure Bounds (K : ℝ) : Prop where
  one : 1 ≤ K
  card : (Fintype.card H : ℝ) ≤ K
  cap : resourceCap M ≤ K
  floor : ∀ i s, (lower M i s)⁻¹ ≤ K
  utility : ∀ i s, (M.taste i s * (resourceCap M)^(-M.gamma i))⁻¹ ≤ K
  lip : ∀ i s, ∀ x ∈ Icc (lower M i s) (resourceCap M),
    ∀ y ∈ Icc (lower M i s) (resourceCap M),
      |flow M i s x - flow M i s y| ≤ K * |x-y|

theorem bounds_exist : ∃ K, Bounds M K := by
  have loc (i : H) (s : S) : ∃ B : ℝ, ∀ x ∈ Icc (lower M i s) (resourceCap M),
      ‖deriv (flow M i s) x‖ ≤ B := by
    have hc : ContinuousOn (fun x => ‖deriv (flow M i s) x‖)
        (Icc (lower M i s) (resourceCap M)) := by
      intro x hx
      have hx0 := (lower_pos M i s).trans_le hx.1
      have h : ContDiffAt ℝ 1 (flow M i s) x := by
        unfold flow rawFlow
        exact contDiffAt_const.mul ((contDiffAt_id.rpow_const_of_ne hx0.ne').mul (contDiffAt_id.sub contDiffAt_const))
      simp only [norm_deriv_eq_norm_fderiv]
      exact (h.fderiv_right (m := 0) (by simp)).continuousAt.norm.continuousWithinAt
    obtain ⟨B,hB⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
    exact ⟨B,fun x hx => hB (mem_image_of_mem _ hx)⟩
  choose B hB using loc
  let C : H × S → ℝ := fun p => max (B p.1 p.2) (max (lower M p.1 p.2)⁻¹
    (M.taste p.1 p.2 * (resourceCap M)^(-M.gamma p.1))⁻¹)
  obtain ⟨b,hb⟩ := (Set.finite_range C).bddAbove
  let K := max (max 1 (Fintype.card H : ℝ)) (max (resourceCap M) b)
  have le (i : H) (s : S) : C (i,s) ≤ K :=
    (hb (Set.mem_range_self _)).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨K,⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
    fun i s => (le_max_left _ _).trans ((le_max_right _ _).trans (le i s)),
    fun i s => (le_max_right _ _).trans ((le_max_right _ _).trans (le i s)),?_⟩⟩
  intro i s x hx y hy
  have hd : ∀ u ∈ Icc (lower M i s) (resourceCap M), DifferentiableAt ℝ (flow M i s) u := by
    intro u hu
    have hu0 := (lower_pos M i s).trans_le hu.1
    unfold flow rawFlow
    exact (differentiableAt_const _).mul ((differentiableAt_id.rpow_const
      (Or.inl hu0.ne')).mul (differentiableAt_id.sub (differentiableAt_const _)))
  have h := (convex_Icc (lower M i s) (resourceCap M)).norm_image_sub_le_of_norm_deriv_le
    hd (fun u h => (hB i s u h).trans ((le_max_left _ _).trans (le i s))) hy hx
  simpa only [Real.norm_eq_abs] using h


variable {M} {T : EventTree M J} {μ : H → ℝ} {z y : AllocationPrices H J} {K : ℝ}

theorem range_c (hz : InnerConfiguration M T μ z) (hb : M.beta ≤ 1/2) (i : H) (n : J) :
    z.consumption i n ∈ Icc (lower M i (T.shock n)) (resourceCap M) := by
  refine ⟨?_, (hz.consumption_le_resources i n).trans (resources_le_cap M _)⟩
  have hp := surplusCap_pos M i
  have ht := M.taste_pos i (T.shock n)
  apply consumption_lower_of_flow (M.gamma_pos i) (M.floor_pos i (T.shock n))
    (show 0 < 2 * surplusCap M i / M.taste i (T.shock n) by positivity) (hz.consumption_pos i n)
  rw [← neg_div]
  apply (div_le_iff₀ ht).mpr
  rw [mul_comm _ (M.taste i (T.shock n))]
  refine le_trans (neg_le_neg ?_) (inner_flow_lower_bound hz i n)
  rw [div_le_iff₀ (sub_pos.mpr M.beta_lt_one)]
  nlinarith

def Z (M : Economy H S) (T : EventTree M J) (z : AllocationPrices H J) (i : H) (n : J) :=
  nodeQ M T z n i * infiniteWealth M T i z.price (z.consumption i) n / discountProbability M T n

theorem Z_nonneg (hz : InnerConfiguration M T μ z) (i : H) (n : J) : 0 ≤ Z M T z i n :=
  div_nonneg (mul_nonneg (inner_nodeQ_pos hz i n).le (hz.wealth_nonneg i n))
    (discountProbability_pos M T n).le

theorem Z_bound (hz : InnerConfiguration M T μ z) (i : H) (n : J) :
    Z M T z i n ≤ surplusCap M i / (1-M.beta) := by
  rw [Z,div_le_iff₀ (discountProbability_pos M T n),mul_comm _ (discountProbability M T n)]
  exact inner_weighted_wealth_bound hz i n

def future (M : Economy H S) (T : EventTree M J) (z : AllocationPrices H J) (i : H) (n : J) :=
  (∑ m ∈ T.children n, discountProbability M T m * Z M T z i m) / discountProbability M T n

theorem Z_split (hz : InnerConfiguration M T μ z) (i : H) (n : J) :
    Z M T z i n = flow M i (T.shock n) (z.consumption i n) + future M T z i n := by
  let f (j : J) := discountProbability M T j * flow M i (T.shock j) (z.consumption i j)
  have hf : Summable f := by
    simpa only [if_pos, root_ancestor, f] using (inner_weighted_wealth hz i T.root).1
  have e (j : J) : discountProbability M T j * Z M T z i j = subtreeFlow M T f j := by
    rw [Z,mul_div_cancel₀ _ (discountProbability_pos M T j).ne']
    exact (inner_weighted_wealth hz i j).2
  apply mul_left_cancel₀ (discountProbability_pos M T n).ne'
  rw [e,subtreeFlow_split M T hf,mul_add,future,mul_div_cancel₀ _ (discountProbability_pos M T n).ne']
  simp_rw [e]
  rfl

theorem future_bound {u : ℝ} {i : H} {n : J}
    (h : ∀ m ∈ T.children n, Z M T z i m - Z M T y i m ≤ u) :
    future M T z i n - future M T y i n ≤ M.beta * u := by
  have e : ∑ m ∈ T.children n, discountProbability M T m =
      discountProbability M T n * M.beta := by
    have e' : generation M T n 1 = T.children n := by
      rw [generation_succ]
      simp [generation]
    simpa only [e',pow_one] using generation_discount_sum M T n 1
  rw [future,future,← sub_div,div_le_iff₀ (discountProbability_pos M T n),
    ← Finset.sum_sub_distrib, mul_comm (M.beta * u),← mul_assoc,← e,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m hm
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (h m hm) (discountProbability_pos M T m).le


def growth (T : EventTree M J) (z : AllocationPrices H J) (n : J) :=
  if n = T.root then z.price n else z.price n / z.price (T.parent n)

theorem euler_compare (hz : InnerConfiguration M T μ z) (hy : InnerConfiguration M T μ y)
    (i : H) (n : J) (h : growth T y n ≤ growth T z n)
    (he : nodeQ M T z n i = incomingQ M T μ z i n) :
    if n = T.root then z.consumption i n ≤ y.consumption i n else
      z.consumption i n / z.consumption i (T.parent n) ≤
      y.consumption i n / y.consumption i (T.parent n) := by
  have hq := hy.multiplier_drop i n
  have hu := utilityWeight_pos M T i n
  have hu' := utilityWeight_pos M T i (T.parent n)
  have hg := neg_lt_zero.mpr (M.gamma_pos i)
  by_cases hn : n = T.root
  · simp only [growth, incomingQ, if_pos hn, nodeQ, Real.rpow_eq_pow] at h he hq ⊢
    apply (Real.rpow_le_rpow_iff_of_neg (hy.consumption_pos _ _) (hz.consumption_pos _ _) hg).mp
    apply (mul_le_mul_left hu).mp
    rw [div_eq_iff (hz.price_pos n).ne'] at he
    rw [he]
    exact ((div_le_iff₀ (hy.price_pos _)).mp hq).trans
      (mul_le_mul_of_nonneg_left h (hz.mu_pos i).le)
  · simp only [growth, incomingQ, if_neg hn, nodeQ, Real.rpow_eq_pow] at h he hq ⊢
    apply (Real.rpow_le_rpow_iff_of_neg
      (div_pos (hy.consumption_pos _ _) (hy.consumption_pos _ _))
      (div_pos (hz.consumption_pos _ _) (hz.consumption_pos _ _)) hg).mp
    rw [Real.div_rpow (hy.consumption_pos _ _).le (hy.consumption_pos _ _).le,
      Real.div_rpow (hz.consumption_pos _ _).le (hz.consumption_pos _ _).le]
    have dp := hz.price_pos
    have ep := hy.price_pos
    have ac := Real.rpow_pos_of_pos (hy.consumption_pos i (T.parent n)) (-M.gamma i)
    have bc := Real.rpow_pos_of_pos (hz.consumption_pos i (T.parent n)) (-M.gamma i)
    have le : (y.consumption i n) ^ (-M.gamma i) /
        (y.consumption i (T.parent n)) ^ (-M.gamma i) ≤
        (utilityWeight M T i (T.parent n) / utilityWeight M T i n) *
          (y.price n / y.price (T.parent n)) := by
      rw [div_le_div_iff₀ (ep n) (ep _)] at hq
      rw [div_mul_div_comm, div_le_div_iff₀ ac (mul_pos hu (ep _))]
      nlinarith only [hq]
    have eq : (z.consumption i n) ^ (-M.gamma i) /
        (z.consumption i (T.parent n)) ^ (-M.gamma i) =
        (utilityWeight M T i (T.parent n) / utilityWeight M T i n) *
          (z.price n / z.price (T.parent n)) := by
      rw [div_eq_div_iff (dp n).ne' (dp _).ne'] at he
      rw [div_mul_div_comm, div_eq_div_iff bc.ne' (mul_pos hu (dp _)).ne']
      nlinarith only [he]
    exact le.trans ((mul_le_mul_of_nonneg_left h (div_pos hu' hu).le).trans eq.ge)

theorem binding_change (b : Bounds M K) (hz : InnerConfiguration M T μ z)
    (hy : InnerConfiguration M T μ y) (i : H) (n : J) {u : ℝ}
    (he : Z M T z i n = 0) (hc : y.consumption i n < z.consumption i n)
    (hf : future M T y i n - future M T z i n ≤ u) :
    z.consumption i n - y.consumption i n ≤ K * u := by
  have hp := hz.consumption_pos i n
  have ht := M.taste_pos i (T.shock n)
  have hdn : 0 ≤ future M T z i n :=
    div_nonneg (Finset.sum_nonneg (fun m _ =>
      mul_nonneg (discountProbability_pos M T m).le (Z_nonneg hz i m))) (discountProbability_pos M T n).le
  have h1 := Z_split hz i n
  have h2 := Z_split hy i n
  have h3 : flow M i (T.shock n) (z.consumption i n) ≤ 0 := by linarith only [he,h1,hdn]
  have h4 : flow M i (T.shock n) (z.consumption i n) -
      flow M i (T.shock n) (y.consumption i n) ≤ u := by
    linarith only [Z_nonneg hy i n, he,h1,h2,hf]
  simp only [flow,rawFlow,Real.rpow_eq_pow] at h3 h4
  have hg := neg_nonpos.mpr (M.gamma_pos i).le
  have hle : z.consumption i n ≤ M.floor i (T.shock n) := by
    by_contra! e
    exact (not_lt.mpr h3) (mul_pos ht (mul_pos (Real.rpow_pos_of_pos hp _) (sub_pos.mpr e)))
  have h5 := mul_le_mul_of_nonpos_right
    (Real.rpow_le_rpow_of_nonpos (hy.consumption_pos i n) hc.le hg)
    (sub_nonpos.mpr (hc.le.trans hle))
  have h6 := Real.rpow_le_rpow_of_nonpos hp
    ((hz.consumption_le_resources i n).trans (resources_le_cap M _)) hg
  have h7 : (M.taste i (T.shock n) * resourceCap M ^ (-M.gamma i)) *
      (z.consumption i n - y.consumption i n) ≤ u := by
    nlinarith only [h4,mul_le_mul_of_nonneg_left h5 ht.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 (sub_nonneg.mpr hc.le)) ht.le]
  have h8 := mul_pos ht (Real.rpow_pos_of_pos (resourceCap_pos M) (-M.gamma i))
  have ku := (mul_pos h8 (sub_pos.mpr hc)).trans_le h7
  exact (le_inv_mul_iff₀ h8).mpr h7 |>.trans (mul_le_mul_of_nonneg_right (b.utility i _) ku.le)

