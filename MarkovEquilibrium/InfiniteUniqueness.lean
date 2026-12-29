import MarkovEquilibrium.UniformTightness
import MarkovEquilibrium.TruncationBridge
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Infinite continuation uniqueness from finite CRRA energy

The limiting argument uses finite node cutoffs of the actual event tree and
summable domination by the two actual price systems.
-/

noncomputable section
open scoped BigOperators
open Filter Topology Classical

namespace MarkovEquilibrium.InfiniteUniqueness
open Model Continuation UniformTightness PrimitiveBounds

/-- Extend a function on a finite node cutoff by zero. -/
def extendFinite {J : Type*} (F : ℕ → Finset J)
    (f : ∀ K, {n // n ∈ F K} → ℝ) (K : ℕ) (n : J) : ℝ :=
  if hn : n ∈ F K then f K ⟨n, hn⟩ else 0

theorem tsum_extendFinite {J : Type*} (F : ℕ → Finset J)
    (f : ∀ K, {n // n ∈ F K} → ℝ) (K : ℕ) :
    (∑' n, extendFinite F f K n) = ∑ n : {n // n ∈ F K}, f K n := by
  have heq : (∑' n, extendFinite F f K n) = ∑ n ∈ F K, extendFinite F f K n := by
    apply tsum_eq_sum
    intro n hn
    exact dif_neg hn
  rw [heq, ← Finset.sum_coe_sort (F K) (extendFinite F f K)]
  apply Finset.sum_congr rfl
  intro n _
  exact dif_pos n.property

/-- The infinite-energy limit works on any countable node set and finite
exhaustion; no enumeration of the tree as a time line is used. -/
theorem eq_of_finite_energy_dominated_limit {J : Type*}
    (F : ℕ → Finset J) (d x y : J → ℝ)
    (r : ∀ K, {n // n ∈ F K} → ℝ) (bound : J → ℝ)
    (hcover : ∀ n, ∀ᶠ K in atTop, n ∈ F K)
    (hd : ∀ n, 0 < d n)
    (henergy : ∀ K,
      (∑ n : {n // n ∈ F K}, d n * (x n - y n) ^ 2) ≤ ∑ n : {n // n ∈ F K}, r K n)
    (hbound0 : ∀ n, 0 ≤ bound n) (hsum : Summable bound)
    (hpoint : ∀ n, Tendsto (fun K => extendFinite F r K n) atTop (𝓝 0))
    (hbound : ∀ K (n : {n // n ∈ F K}), ‖r K n‖ ≤ bound n) : x = y := by
  have hdom : ∀ᶠ K in atTop, ∀ n, ‖extendFinite F r K n‖ ≤ bound n := by
    apply Filter.Eventually.of_forall
    intro K n
    unfold extendFinite
    split_ifs with hn
    · exact hbound K ⟨n, hn⟩
    · simpa using hbound0 n
  have hlim : Tendsto (fun K => ∑ n : {n // n ∈ F K}, r K n) atTop (𝓝 0) := by
    simpa only [tsum_extendFinite, tsum_zero] using
      tendsto_tsum_of_dominated_convergence hsum hpoint hdom
  funext n
  have hle : ∀ᶠ K in atTop,
      d n * (x n - y n) ^ 2 ≤ ∑ j : {j // j ∈ F K}, r K j := by
    filter_upwards [hcover n] with K hn
    have hs : d n * (x n - y n) ^ 2 ≤
        ∑ j : {j // j ∈ F K}, d j * (x j - y j) ^ 2 :=
      Finset.single_le_sum (fun (j : {j // j ∈ F K}) _ => mul_nonneg (hd j).le (sq_nonneg (x j - y j)))
        (Finset.mem_univ (⟨n, hn⟩ : {n // n ∈ F K}))
    exact hs.trans (henergy K)
  have hnonpos := ge_of_tendsto hlim hle
  have hzero : d n * (x n - y n) ^ 2 = 0 :=
    le_antisymm hnonpos (mul_nonneg (hd n).le (sq_nonneg _))
  exact sub_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp hzero).resolve_left (hd n).ne'))

/-- A uniform bound on the finite consumption residuals yields a summable
bound on the square-root-price energy summand. -/
theorem energy_summand_abs_bound {x y r s A : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 ≤ A)
    (hr : |r| ≤ A) (hs : |s| ≤ A) :
    |(x - y) * (x * r - y * s)| ≤ 2 * A * (x ^ 2 + y ^ 2) := by
  have hleft : |x - y| ≤ x + y := by
    simpa only [abs_of_nonneg hx, abs_of_nonneg hy] using abs_sub x y
  have hright : |x * r - y * s| ≤ (x + y) * A := by
    calc
      |x * r - y * s| ≤ |x * r| + |y * s| := abs_sub _ _
      _ = x * |r| + y * |s| := by rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
      _ ≤ x * A + y * A := add_le_add
        (mul_le_mul_of_nonneg_left hr hx) (mul_le_mul_of_nonneg_left hs hy)
      _ = (x + y) * A := by ring
  rw [abs_mul]
  calc
    |x - y| * |x * r - y * s| ≤ (x + y) * ((x + y) * A) :=
      mul_le_mul hleft hright (abs_nonneg _) (add_nonneg hx hy)
    _ ≤ 2 * A * (x ^ 2 + y ^ 2) := by
      nlinarith [mul_nonneg hA (sq_nonneg (x - y))]

section Economy
variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable {M : Economy H S} {T : EventTree M J} {μ : H → ℝ}
variable {z : AllocationPrices H J}

theorem inner_price_summable (hz : InnerConfiguration M T μ z) : Summable z.price := by
  apply Summable.of_nonneg_of_le (fun n => (hz.price_pos n).le)
    (f := fun n => (z.price n * M.resources (T.shock n)) * (slackFloor M)⁻¹)
  · intro n
    have hE : slackFloor M ≤ M.resources (T.shock n) :=
      (slackFloor_le M _).trans (ContinuationAccounting.slack_le_resources M _)
    have hmul := mul_le_mul_of_nonneg_left hE (hz.price_pos n).le
    apply (le_div_iff₀ (slackFloor_pos M)).mpr
    simpa only [div_eq_mul_inv] using hmul
  · exact hz.finite_present_value.mul_right _


open FiniteTruncation TruncationBridge FinitePrimitives

/-- The actual finite trees exhaust the node set. -/
theorem truncationSet_tendsto (M : Economy H S) (T : EventTree M J) :
    Tendsto (truncationSet M T) atTop atTop := by
  apply tendsto_atTop.mpr
  intro s
  filter_upwards [eventually_ge_atTop (s.sup T.depth)] with K hK
  intro n hn
  exact (mem_truncationSet_iff M T K n).mpr ((Finset.le_sup hn).trans hK)

theorem pv_complement_tendsto (M : Economy H S) (T : EventTree M J) (p : J → ℝ) :
    Tendsto (fun K => ∑' n : {n // n ∉ truncationSet M T K},
      p n.val * M.resources (T.shock n.val)) atTop (𝓝 0) :=
  (tendsto_tsum_compl_atTop_zero (fun n => p n * M.resources (T.shock n))).comp
    (truncationSet_tendsto M T)

/-- At every fixed node, the actual finite auxiliary demands converge to
the infinite configuration at the same prices. -/
theorem finite_consumption_tendsto
    (hz : InnerConfiguration M T μ z)
    (c : ∀ K, H → Node M T K → ℝ) (ν : ∀ K, H → Node M T K → ℝ)
    (hc : ∀ K, FiniteKKT (economy M T μ hz.mu_pos K)
      (fun n => z.price n.val) (c K) (ν K)) (h : H) (n : J) :
    Tendsto (fun K => extendFinite (truncationSet M T) (fun K => c K h) K n)
      atTop (𝓝 (z.consumption h n)) := by
  let error : ℕ → ℝ := fun K => if hn : n ∈ truncationSet M T K
    then c K h ⟨n, hn⟩ - z.consumption h n else 0
  have hnonneg : ∀ K, 0 ≤ error K := by
    intro K
    dsimp [error]
    split_ifs with hn
    · exact sub_nonneg.mpr ((finite_approximation M T hz K (c K) (ν K) (hc K)).1 h ⟨n, hn⟩)
    · rfl
  have hbound : ∀ K, error K ≤
      (∑' j : {j // j ∉ truncationSet M T K}, z.price j.val * M.resources (T.shock j.val)) /
        z.price n := by
    intro K
    dsimp [error]
    split_ifs with hn
    · have happrox := finite_approximation M T hz K (c K) (ν K) (hc K)
      have hsingle : z.price n * (c K h ⟨n, hn⟩ - z.consumption h n) ≤
          ∑ j : Node M T K, z.price j.val * (c K h j - z.consumption h j.val) :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hz.price_pos j.val).le
          (sub_nonneg.mpr (happrox.1 h j))) (Finset.mem_univ (⟨n, hn⟩ : Node M T K))
      apply (le_div_iff₀ (hz.price_pos n)).mpr
      simpa only [mul_comm] using hsingle.trans (happrox.2 h)
    · exact div_nonneg
        (tsum_nonneg (fun j => mul_nonneg (hz.price_pos j.val).le (resources_nonneg M _)))
        (hz.price_pos n).le
  have herr : Tendsto error atTop (𝓝 0) :=
    squeeze_zero hnonneg hbound (by
      simpa only [zero_div] using (pv_complement_tendsto M T z.price).div_const (z.price n))
  have hplus : Tendsto (fun K => error K + z.consumption h n)
      atTop (𝓝 (z.consumption h n)) := by
    simpa only [zero_add] using herr.add_const (z.consumption h n)
  apply hplus.congr'
  filter_upwards [eventually_ge_atTop (T.depth n)] with K hK
  have hn := (mem_truncationSet_iff M T K n).mpr hK
  simp only [error, extendFinite, dif_pos hn, sub_add_cancel]

/-- A primitive, horizon-independent bound on finite excess consumption. -/
def residualCap (M : Economy H S) : ℝ :=
  resourceCap M + ∑ h, (resourceCap M) ^ 2 / uniformConsumptionFloor M h

theorem residualCap_nonneg (M : Economy H S) : 0 ≤ residualCap M :=
  add_nonneg (resourceCap_pos M).le
    (Finset.sum_nonneg (fun h _ => div_nonneg (sq_nonneg _) (uniformConsumptionFloor_pos M h).le))

theorem finite_residual_abs_bound
    (hz : InnerConfiguration M T μ z) (K : ℕ)
    (c ν : H → Node M T K → ℝ)
    (hc : FiniteKKT (economy M T μ hz.mu_pos K) (fun n => z.price n.val) c ν)
    (n : Node M T K) :
    |M.resources (T.shock n.val) - ∑ h, c h n| ≤ residualCap M := by
  have hsum0 : 0 ≤ ∑ h, c h n := Finset.sum_nonneg (fun h _ => (hc.2.1 h n).le)
  have hsum : (∑ h, c h n) ≤ ∑ h, (resourceCap M) ^ 2 / uniformConsumptionFloor M h :=
    Finset.sum_le_sum (fun h _ => finite_consumption_bound M T hz K c ν hc h n)
  have hE0 := resources_nonneg M (T.shock n.val)
  have hE := resources_le_cap M (T.shock n.val)
  have hcap0 := (resourceCap_pos M).le
  have hcs0 : 0 ≤ ∑ h, (resourceCap M) ^ 2 / uniformConsumptionFloor M h :=
    Finset.sum_nonneg (fun h _ => div_nonneg (sq_nonneg _) (uniformConsumptionFloor_pos M h).le)
  apply abs_le.mpr
  unfold residualCap
  constructor <;> linarith


/-- The finite primitive energy theorem at two arbitrary KKT witnesses.
The single-valued demand required internally is derived from KKT uniqueness. -/
theorem finite_energy_at_solutions
    {N : Type*} [Fintype N] (F : FiniteEconomy H N)
    (hex : FiniteKKTExistence F) (hgamma : ∀ h, F.gamma h ≤ 2)
    (p q : N → ℝ) (c d ν ξ : H → N → ℝ)
    (hc : FiniteKKT F p c ν) (hd : FiniteKKT F q d ξ) :
    (∑ n, (F.resources n - ∑ h, F.floor h n) *
      (Real.sqrt (p n) - Real.sqrt (q n)) ^ 2) ≤
      ∑ n, (Real.sqrt (p n) - Real.sqrt (q n)) *
        (Real.sqrt (p n) * (F.resources n - ∑ h, c h n) -
          Real.sqrt (q n) * (F.resources n - ∑ h, d h n)) := by
  let D : PriceDomain N → H → N → ℝ := fun r => Classical.choose (hex r)
  have hD : ∀ r, ∃ v, FiniteKKT F r.val (D r) v := fun r => Classical.choose_spec (hex r)
  let x : PriceDomain N := ⟨fun n => Real.sqrt (p n), fun n => Real.sqrt_pos.mpr (hc.1 n)⟩
  let y : PriceDomain N := ⟨fun n => Real.sqrt (q n), fun n => Real.sqrt_pos.mpr (hd.1 n)⟩
  have hxp : (squarePrice x).val = p := funext fun n => Real.sq_sqrt (hc.1 n).le
  have hyq : (squarePrice y).val = q := funext fun n => Real.sq_sqrt (hd.1 n).le
  have hcx : D (squarePrice x) = c := by
    obtain ⟨v, hv⟩ := hD (squarePrice x)
    rw [hxp] at hv
    exact finiteKKT_consumption_unique F p _ _ v ν hv hc
  have hdy : D (squarePrice y) = d := by
    obtain ⟨v, hv⟩ := hD (squarePrice y)
    rw [hyq] at hv
    exact finiteKKT_consumption_unique F q _ _ v ξ hv hd
  have he := finiteKKT_aggregate_energy F D hD hgamma x y
  simpa only [aggregateResidual, hcx, hdy, x, y] using he

/-- Infinite continuation prices are unique for household-specific
`0 < gamma_h ≤ 2`. The only additional hypothesis is existence of finite
auxiliary KKT demands; finite energy, approximation, domination and the
limiting argument are all proved from the primitives. -/
theorem innerConfiguration_prices_unique
    {w : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) (hw : InnerConfiguration M T μ w)
    (hex : ∀ K, FiniteKKTExistence (economy M T μ hz.mu_pos K))
    (hgamma : ∀ h, M.gamma h ≤ 2) : z.price = w.price := by
  choose c ν hc using (fun K => hex K
    (⟨fun n => z.price n.val, fun n => hz.price_pos n.val⟩ : PriceDomain (Node M T K)))
  choose d ξ hd using (fun K => hex K
    (⟨fun n => w.price n.val, fun n => hw.price_pos n.val⟩ : PriceDomain (Node M T K)))
  let r : ∀ K, Node M T K → ℝ := fun K n =>
    (Real.sqrt (z.price n.val) - Real.sqrt (w.price n.val)) *
      (Real.sqrt (z.price n.val) * (M.resources (T.shock n.val) - ∑ h, c K h n) -
        Real.sqrt (w.price n.val) * (M.resources (T.shock n.val) - ∑ h, d K h n))
  have henergy : ∀ K,
      (∑ n : Node M T K, M.slack (T.shock n.val) *
        (Real.sqrt (z.price n.val) - Real.sqrt (w.price n.val)) ^ 2) ≤
      ∑ n : Node M T K, r K n := by
    intro K
    have he := finite_energy_at_solutions (economy M T μ hz.mu_pos K) (hex K)
      hgamma (fun n => z.price n.val) (fun n => w.price n.val)
      (c K) (d K) (ν K) (ξ K) (hc K) (hd K)
    simpa only [economy, ContinuationAccounting.resources_sub_floor_sum, r] using he
  have hpoint : ∀ n, Tendsto (fun K => extendFinite (truncationSet M T) r K n) atTop (𝓝 0) := by
    intro n
    have hcp : Tendsto (fun K => ∑ h,
        extendFinite (truncationSet M T) (fun K => c K h) K n)
        atTop (𝓝 (M.resources (T.shock n))) := by
      simpa only [hz.clearing n] using
        tendsto_finset_sum Finset.univ (fun h _ => finite_consumption_tendsto hz c ν hc h n)
    have hdp : Tendsto (fun K => ∑ h,
        extendFinite (truncationSet M T) (fun K => d K h) K n)
        atTop (𝓝 (M.resources (T.shock n))) := by
      simpa only [hw.clearing n] using
        tendsto_finset_sum Finset.univ (fun h _ => finite_consumption_tendsto hw d ξ hd h n)
    have hrp : Tendsto (fun K => M.resources (T.shock n) - ∑ h,
        extendFinite (truncationSet M T) (fun K => c K h) K n) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := M.resources (T.shock n))).sub hcp
    have hrq : Tendsto (fun K => M.resources (T.shock n) - ∑ h,
        extendFinite (truncationSet M T) (fun K => d K h) K n) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := M.resources (T.shock n))).sub hdp
    have hscalar := ((hrp.const_mul (Real.sqrt (z.price n))).sub
      (hrq.const_mul (Real.sqrt (w.price n)))).const_mul
      (Real.sqrt (z.price n) - Real.sqrt (w.price n))
    simp only [mul_zero, sub_self] at hscalar
    apply hscalar.congr'
    filter_upwards [eventually_ge_atTop (T.depth n)] with K hK
    have hn := (mem_truncationSet_iff M T K n).mpr hK
    simp only [extendFinite, dif_pos hn, r]
  have hbound : ∀ K (n : Node M T K), ‖r K n‖ ≤
      2 * residualCap M * (z.price n.val + w.price n.val) := by
    intro K n
    have hh := energy_summand_abs_bound
      (Real.sqrt_nonneg (z.price n.val)) (Real.sqrt_nonneg (w.price n.val))
      (residualCap_nonneg M)
      (finite_residual_abs_bound hz K (c K) (ν K) (hc K) n)
      (finite_residual_abs_bound hw K (d K) (ξ K) (hd K) n)
    simpa only [r, Real.norm_eq_abs, Real.sq_sqrt (hz.price_pos n.val).le,
      Real.sq_sqrt (hw.price_pos n.val).le] using hh
  have heq : (fun n => Real.sqrt (z.price n)) = (fun n => Real.sqrt (w.price n)) := by
    apply eq_of_finite_energy_dominated_limit (truncationSet M T)
      (fun n => M.slack (T.shock n))
      (fun n => Real.sqrt (z.price n)) (fun n => Real.sqrt (w.price n))
      r (fun n => 2 * residualCap M * (z.price n + w.price n))
    · intro n
      exact (eventually_ge_atTop (T.depth n)).mono
        (fun K hK => (mem_truncationSet_iff M T K n).mpr hK)
    · exact fun n => M.pledgeable_sum_pos (T.shock n)
    · exact henergy
    · exact fun n => mul_nonneg (mul_nonneg (by norm_num) (residualCap_nonneg M))
        (add_nonneg (hz.price_pos n).le (hw.price_pos n).le)
    · exact ((inner_price_summable hz).add (inner_price_summable hw)).mul_left _
    · exact hpoint
    · exact hbound
  funext n
  calc
    z.price n = (Real.sqrt (z.price n)) ^ 2 := (Real.sq_sqrt (hz.price_pos n).le).symm
    _ = (Real.sqrt (w.price n)) ^ 2 := congrArg (fun a : ℝ => a ^ 2) (congrFun heq n)
    _ = w.price n := Real.sq_sqrt (hw.price_pos n).le

/-- Full infinite KKT allocation/price uniqueness, with only finite-demand
existence assumed. In particular no continuation uniqueness is a premise. -/
theorem innerConfiguration_unique
    {w : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) (hw : InnerConfiguration M T μ w)
    (hex : ∀ K, FiniteKKTExistence (economy M T μ hz.mu_pos K))
    (hgamma : ∀ h, M.gamma h ≤ 2) : z.price = w.price ∧ z.consumption = w.consumption := by
  have hp := innerConfiguration_prices_unique hz hw hex hgamma
  refine ⟨hp, ?_⟩
  choose c ν hc using (fun K => hex K
    (⟨fun n => z.price n.val, fun n => hz.price_pos n.val⟩ : PriceDomain (Node M T K)))
  have hd : ∀ K, FiniteKKT (economy M T μ hw.mu_pos K)
      (fun n => w.price n.val) (c K) (ν K) := by
    intro K
    simpa only [hp] using hc K
  funext h n
  exact tendsto_nhds_unique (finite_consumption_tendsto hz c ν hc h n)
    (finite_consumption_tendsto hw c ν hd h n)

/-- Equality formulation for downstream policies. -/
theorem innerConfiguration_eq
    {w : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) (hw : InnerConfiguration M T μ w)
    (hex : ∀ K, FiniteKKTExistence (economy M T μ hz.mu_pos K))
    (hgamma : ∀ h, M.gamma h ≤ 2) : z = w := by
  have heq := innerConfiguration_unique hz hw hex hgamma
  cases z
  cases w
  simp_all

end Economy
end MarkovEquilibrium.InfiniteUniqueness
