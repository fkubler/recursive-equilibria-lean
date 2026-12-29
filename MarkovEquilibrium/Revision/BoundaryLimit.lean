import MarkovEquilibrium.Revision.Boundary
import MarkovEquilibrium.PolicyUniform

/-! Infinite-tree extension of (9) including the threshold case. -/

noncomputable section
open scoped BigOperators Topology
open Filter Classical
namespace MarkovEquilibrium.Revision.Boundary
open Model Continuation UniformTightness PrimitiveBounds FiniteTruncation
  TruncationBridge FinitePrimitives InfiniteUniqueness TruncationPrimitives

section Interpolation
variable {N : Type*} [Fintype N] {x y : PriceDomain N} {q t : ℝ}

theorem pair_le {a b c t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : (1-t)*a + t*b = c) : a ≤ c ∨ b ≤ c := by
  by_contra! hn
  rcases lt_or_eq_of_le ht.2 with hl | hl
  · have h₁ := mul_lt_mul_of_pos_left hn.1 (sub_pos.mpr hl)
    have h₂ := mul_le_mul_of_nonneg_left hn.2.le ht.1
    linarith only [h,h₁,h₂]
  · subst t
    linarith

omit [Fintype N] in
theorem point_le (hq : 0 < q) (ht : t ∈ Set.Icc (0:ℝ) 1) (i : N) :
    y.val i ≤ (path x y q t).val i ∨ x.val i ≤ (path x y q t).val i := by
  have hp := (path x y q t).property i
  rw [← Real.rpow_le_rpow_iff (y.property i).le hp.le hq,
      ← Real.rpow_le_rpow_iff (x.property i).le hp.le hq]
  exact pair_le ht (path_power x y hq ht i).symm

omit [Fintype N] in
/-- For any two nodes one endpoint has a smaller relative price at n
than at r. This avoids estimating utility weights along the segment. -/
theorem ratio_le (hq : 0 < q) (ht : t ∈ Set.Icc (0:ℝ) 1) (n r : N) :
    y.val n / (path x y q t).val n ≤ y.val r / (path x y q t).val r ∨
    x.val n / (path x y q t).val n ≤ x.val r / (path x y q t).val r := by
  let P := path x y q t
  have he (i : N) : (1-t)*(y.val i/P.val i)^q + t*(x.val i/P.val i)^q = 1 := by
    rw [Real.div_rpow (y.property i).le (P.property i).le,
      Real.div_rpow (x.property i).le (P.property i).le,← mul_div_assoc,← mul_div_assoc,
      ← add_div,← path_power x y hq ht i]
    exact div_self (Real.rpow_pos_of_pos (P.property i) q).ne'
  have hd : (1-t)*((y.val n/P.val n)^q-(y.val r/P.val r)^q) +
      t*((x.val n/P.val n)^q-(x.val r/P.val r)^q) = 0 := by
    linarith only [he n,he r]
  rcases pair_le ht hd with h | h
  · exact Or.inl ((Real.rpow_le_rpow_iff (div_pos (y.property n) (P.property n)).le
      (div_pos (y.property r) (P.property r)).le hq).mp (sub_nonpos.mp h))
  · exact Or.inr ((Real.rpow_le_rpow_iff (div_pos (x.property n) (P.property n)).le
      (div_pos (x.property r) (P.property r)).le hq).mp (sub_nonpos.mp h))

variable {T : RootedTree N} {μ γ m U : ℝ} {a e c Q W F C R B : N → ℝ}
  {P : PriceDomain N}

theorem free_bound (hγ : 0 < γ) (ha : ∀ i, 0 < a i)
    (h : LocalKKT T μ γ a e x.val c Q W F)
    (hf : LocalKKT T μ γ a e P.val C R B (fun _ => 0))
    (hl : ∀ i, m ≤ c i) (hu : ∀ i, c i ≤ U) (hm : 0 < m)
    (n : N) (hfree : R n = μ) (hp : x.val n ≤ P.val n) :
    C n ≤ U ^ 2 / m := by
  have hc : C n ≤ c n := by
    apply (Real.rpow_le_rpow_iff_of_neg (h.c_pos n) (hf.c_pos n) (neg_neg_of_pos hγ)).mp
    apply (mul_le_mul_left (ha n)).mp
    change a n * Real.rpow (c n) (-γ) ≤ a n * Real.rpow (C n) (-γ)
    rw [h.marginal n,hf.marginal n,hfree]
    exact mul_le_mul hp (h.q_le_mu n) (h.q_pos n).le (P.property n).le
  apply (le_div_iff₀ hm).mpr
  rw [sq]
  exact mul_le_mul (hc.trans (hu n)) ((hl n).trans (hu n)) hm.le
    ((h.c_pos n).le.trans (hu n))

theorem plateau_bound (hγ : 0 < γ) (ha : ∀ i, 0 < a i)
    (h : LocalKKT T μ γ a e x.val c Q W F)
    (hf : LocalKKT T μ γ a e P.val C R B (fun _ => 0))
    (hl : ∀ i, m ≤ c i) (hu : ∀ i, c i ≤ U) (hm : 0 < m)
    (n r : N) (hr : T.Ancestor r n) (heq : R r = R n)
    (hrc : C r ≤ U) (hp : x.val n/P.val n ≤ x.val r/P.val r) :
    C n ≤ U ^ 2 / m := by
  let Q' := fun i => x.val i / P.val i * Q i
  have hq : ∀ i, 0 < Q' i := fun i =>
    mul_pos (div_pos (x.property i) (P.property i)) (h.q_pos i)
  have hqle : Q' n ≤ Q' r := mul_le_mul hp (h.q_le_ancestor hr) (h.q_pos n).le
    (div_pos (x.property r) (P.property r)).le
  have hmarg (i : N) : a i * Real.rpow (c i) (-γ) = P.val i * Q' i := by
    rw [h.marginal]
    dsimp [Q']
    rw [← mul_assoc,mul_div_cancel₀ _ (P.property i).ne']
  have hc (i : N) := crra_ratio_eq hγ (ha i) (P.property i) (hf.c_pos i)
    (h.c_pos i) (hf.q_pos i) (hq i) (hf.marginal i) (hmarg i)
  have hratio : C n/c n ≤ C r/c r := by
    rw [hc n,hc r,heq]
    apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos (hf.q_pos n) _).le
    exact Real.rpow_le_rpow (hq n).le hqle (one_div_pos.mpr hγ).le
  have hU : 0 < U := (h.c_pos n).trans_le (hu n)
  have hrat : C n/c n ≤ U/m := hratio.trans
    ((div_le_div_iff₀ (h.c_pos r) hm).mpr (mul_le_mul hrc (hl r) hm.le hU.le))
  have hh := ((div_le_iff₀ (h.c_pos n)).mp hrat).trans
    (mul_le_mul_of_nonneg_left (hu n) (div_pos hU hm).le)
  exact hh.trans_eq (by ring)

theorem mixed_bound (hγ : 0 < γ) (ha : ∀ i, 0 < a i)
    {d R' W' F' : N → ℝ}
    (h : LocalKKT T μ γ a e x.val c Q W F)
    (h' : LocalKKT T μ γ a e y.val d R' W' F')
    (hf : LocalKKT T μ γ a e (path x y q t).val C R B (fun _ => 0))
    (hl : ∀ i, m ≤ c i) (hu : ∀ i, c i ≤ U)
    (hl' : ∀ i, m ≤ d i) (hu' : ∀ i, d i ≤ U)
    (hm : 0 < m) (he : ∀ i, e i ≤ U)
    (hq : 0 < q) (ht : t ∈ Set.Icc (0:ℝ) 1) (n : N) :
    C n ≤ U ^ 2 / m := by
  rcases exists_binding_plateau_root T μ R hf.q_le n with hfree | ⟨r, hrn, hrq, hrbind⟩
  · rcases point_le (x := x) (y := y) hq ht n with hp|hp
    · exact free_bound hγ ha h' hf hl' hu' hm n hfree hp
    · exact free_bound hγ ha h hf hl hu hm n hfree hp
  · have hrc : C r ≤ U :=
      (finite_consumption_le_floor_at_binding T μ γ a e _ C R B
        (path x y q t).property hf r hrbind).trans (he r)
    rcases ratio_le (x := x) (y := y) hq ht n r with hp|hp
    · exact plateau_bound hγ ha h' hf hl' hu' hm n r hrn hrq hrc hp
    · exact plateau_bound hγ ha h hf hl hu hm n r hrn hrq hrc hp

end Interpolation

theorem residual_bound {x y r s A q : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hr : |r| ≤ A) (hs : |s| ≤ A) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    |(x^q - y^q) * (x^(1-q) * r - y^(1-q) * s)| ≤ 2 * A * (x + y) := by
  have hleft : |x^q - y^q| ≤ (x+y)^q := by
    have h₁ := Real.rpow_le_rpow hx.le (le_add_of_nonneg_right hy.le) hq
    have h₂ := Real.rpow_le_rpow hy.le (le_add_of_nonneg_left hx.le) hq
    have h₃ := Real.rpow_pos_of_pos hx q
    have h₄ := Real.rpow_pos_of_pos hy q
    exact abs_le.mpr (by constructor <;> linarith)
  have hright : |x^(1-q) * r - y^(1-q) * s| ≤ (x+y)^(1-q)*A+(x+y)^(1-q)*A := by
    have h₁ := Real.rpow_le_rpow hx.le (le_add_of_nonneg_right hy.le) (sub_nonneg.mpr hq')
    have h₂ := Real.rpow_le_rpow hy.le (le_add_of_nonneg_left hx.le) (sub_nonneg.mpr hq')
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx _),abs_of_pos (Real.rpow_pos_of_pos hy _)]
    exact add_le_add (mul_le_mul h₁ hr (abs_nonneg _) (by positivity))
      (mul_le_mul h₂ hs (abs_nonneg _) (by positivity))
  rw [abs_mul]
  refine (mul_le_mul hleft hright (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_add,← mul_assoc,← Real.rpow_add (add_pos hx hy),
    show q + (1-q) = (1:ℝ) by ring, Real.rpow_one]
  ring

variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable {M : Economy H S} {T : EventTree M J} {μ : H → ℝ}
variable {z w : AllocationPrices H J}

/-- One constant for all cutoffs, shocks, households, segments and continuations. -/
theorem uniform_ratio (M : Economy H S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h s, (resourceCap M)^2 / uniformConsumptionFloor M h ≤
      K * M.floor h s := by
  let R := fun i : H × S => (resourceCap M)^2 / uniformConsumptionFloor M i.1 / M.floor i.1 i.2
  have hr (i : H × S) : 0 ≤ R i := div_nonneg
    (div_nonneg (sq_nonneg _) (uniformConsumptionFloor_pos M i.1).le) (M.floor_pos i.1 i.2).le
  refine ⟨∑ i, R i,Finset.sum_nonneg (fun i _ => hr i),?_⟩
  intro h s
  have hs : R (h,s) ≤ ∑ i, R i := Finset.single_le_sum (f := R) (fun i _ => hr i) (Finset.mem_univ (h,s))
  apply (div_le_iff₀ (M.floor_pos h s)).mp
  exact hs

theorem mixed_demand_bound
    (hz : InnerConfiguration M T μ z) (hw : InnerConfiguration M T μ w)
    (K : ℕ) (q t : ℝ) (hq : 0 < q) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : H) (n : Node M T K) :
    demand (economy M T μ hz.mu_pos K)
      (path ⟨fun i => z.price i.val,fun i => hz.price_pos i.val⟩
        ⟨fun i => w.price i.val,fun i => hw.price_pos i.val⟩ q t) h n ≤
      (resourceCap M)^2 / uniformConsumptionFloor M h := by
  let x : PriceDomain (Node M T K) := ⟨fun i => z.price i.val,fun i => hz.price_pos i.val⟩
  let y : PriceDomain (Node M T K) := ⟨fun i => w.price i.val,fun i => hw.price_pos i.val⟩
  obtain ⟨ν,hν⟩ := demand_has_kkt (economy M T μ hz.mu_pos K) (path x y q t)
  exact mixed_bound (x := x) (y := y) (M.gamma_pos h)
    (fun i => utilityWeight_pos M T h i.val) (inner_to_local M T hz K h)
    (inner_to_local M T hw K h)
    (finiteKKT_to_local M T μ hz.mu_pos K _ _ ν hν h)
    (fun i => inner_consumption_uniform_lower hz h i.val)
    (fun i => (hz.consumption_le_resources h i.val).trans (resources_le_cap M _))
    (fun i => inner_consumption_uniform_lower hw h i.val)
    (fun i => (hw.consumption_le_resources h i.val).trans (resources_le_cap M _))
    (uniformConsumptionFloor_pos M h)
    (fun i => (floor_le_resources M h (T.shock i.val)).trans (resources_le_cap M _))
    hq ht n

end MarkovEquilibrium.Revision.Boundary
