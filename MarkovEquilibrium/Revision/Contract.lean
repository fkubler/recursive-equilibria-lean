import MarkovEquilibrium.Revision.Impatience
noncomputable section
namespace MarkovEquilibrium.Revision.Impatient
open Model PrimitiveBounds TreeProbability Continuation ContinuationAccounting Set Classical
variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable {M : Economy H S} {T : EventTree M J} {μ : H → ℝ}
variable {z y : AllocationPrices H J} {K : ℝ}

theorem growth_bound (b : Bounds M K) (hb : M.beta ≤ 1/2)
    (hz : InnerConfiguration M T μ z) (hy : InnerConfiguration M T μ y)
    (n : J) (i : H) {u : ℝ} (hu : 0 ≤ u) (h : growth T y n ≤ growth T z n)
    (hprev : n ≠ T.root → z.consumption i (T.parent n) - y.consumption i (T.parent n) ≤ u)
    (hf : future M T y i n - future M T z i n ≤ u) :
    z.consumption i n - y.consumption i n ≤ K^2 * u := by
  have hk := b.one
  have hk0 : 0 < K := by linarith
  rcases le_or_gt (z.consumption i n) (y.consumption i n) with hc | hc
  · exact (sub_nonpos.mpr hc).trans (by positivity)
  rcases (hz.multiplier_drop i n).eq_or_lt with he | he
  · have hcmp := euler_compare hz hy i n h he
    by_cases hn : n = T.root
    · rw [if_pos hn] at hcmp
      exact (not_le.mpr hc hcmp).elim
    rw [if_neg hn,div_le_div_iff₀ (hz.consumption_pos _ _) (hy.consumption_pos _ _)] at hcmp
    have hp := hy.consumption_pos i (T.parent n)
    have hl : (y.consumption i (T.parent n))⁻¹ ≤ K := by
      have hh := one_div_le_one_div_of_le (lower_pos M _ _) (range_c hy hb i (T.parent n)).1
      rw [one_div,one_div] at hh
      exact hh.trans (b.floor _ _)
    have h1 : (z.consumption i n - y.consumption i n) * y.consumption i (T.parent n)
        ≤ K * u := by
      have ht := mul_le_mul_of_nonneg_left (hprev hn) (hy.consumption_pos i n).le
      have hu' := mul_le_mul_of_nonneg_right (((range_c hy hb i n).2).trans b.cap) hu
      nlinarith only [ht,hu',hcmp]
    calc
      _ ≤ K * u / y.consumption i (T.parent n) := (le_div_iff₀ hp).mpr h1
      _ = K * u * (y.consumption i (T.parent n))⁻¹ := div_eq_mul_inv _ _
      _ ≤ K * u * K := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by ring
  · have hw := (mul_eq_zero.mp (hz.complementarity i n)).resolve_left (sub_pos.mpr he).ne'
    have he0 : Z M T z i n = 0 := by simp [Z,hw]
    exact (binding_change b hz hy i n he0 hc hf).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) hu)

private theorem cleared_bound (b : Bounds M K) (hz : InnerConfiguration M T μ z)
    (hy : InnerConfiguration M T μ y) (n : J) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, z.consumption i n - y.consumption i n ≤ K^2 * u) (i : H) :
    |z.consumption i n - y.consumption i n| ≤ K^3 * u := by
  have hk := b.one
  have hs : K^2 * u ≤ K^3 * u := by
    apply mul_le_mul_of_nonneg_right _ hu
    exact pow_le_pow_right₀ hk (by decide)
  have hsum := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => K^2*u - (z.consumption j n - y.consumption j n))
    (fun j _ => sub_nonneg.mpr (h j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hz.clearing,hy.clearing,
    sub_self,sub_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have h₀ : 0 ≤ K^2*u := by positivity
  dsimp only at hsum
  exact abs_le.mpr ⟨by nlinarith only [h₀,hsum,mul_le_mul_of_nonneg_right b.card h₀],
    (h i).trans hs⟩


def rate (K : ℝ) := 4 * K^4

theorem rate_one (b : Bounds M K) : 1 ≤ rate K := by
  unfold rate
  linarith only [one_le_pow₀ b.one (n := 4)]

def Estimate (M : Economy H S) (T : EventTree M J) (z y : AllocationPrices H J) (K A : ℝ) :=
  ∀ n i, |z.consumption i n - y.consumption i n| ≤ A * rate K ^ T.depth n ∧
    |Z M T z i n - Z M T y i n| ≤ A * rate K ^ T.depth n

theorem contract (b : Bounds M K) (hb : M.beta ≤ 1/2) (hsmall : M.beta * rate K ^ 2 ≤ 1)
    (hz : InnerConfiguration M T μ z) (hy : InnerConfiguration M T μ y)
    {A : ℝ} (ha : 0 ≤ A) (he : Estimate M T z y K A) : Estimate M T z y K (A/2) := by
  intro n i
  let u := A * rate K ^ T.depth n / rate K
  have hr : 0 < rate K := zero_lt_one.trans_le (rate_one b)
  have hk : 0 < K := zero_lt_one.trans_le b.one
  have hu : 0 ≤ u := by unfold u; positivity
  have heq : u * rate K = A * rate K ^ T.depth n := div_mul_cancel₀ _ hr.ne'
  have prev (j : H) (hn : n ≠ T.root) :
      |z.consumption j (T.parent n) - y.consumption j (T.parent n)| ≤ u := by
    apply (he (T.parent n) j).1.trans
    apply le_of_eq
    unfold u
    rw [← T.depth_parent n hn,pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hr.ne']
  have nxt (j : H) (m : J) (hm : m ∈ T.children n) :
      |Z M T z j m - Z M T y j m| ≤ u * rate K ^ 2 := by
    have e := (T.child_iff _ _).mp hm
    have ed := T.depth_parent m e.1
    rw [e.2] at ed
    apply (he m j).2.trans
    rw [← ed,pow_succ,← mul_assoc,← heq]
    exact le_of_eq (by ring)
  have fut (j : H) : |future M T z j n - future M T y j n| ≤ u := by
    have hl : M.beta * (u * rate K^2) ≤ u := by
      nlinarith only [mul_le_mul_of_nonneg_left hsmall hu]
    apply abs_sub_le_iff.mpr
    exact ⟨(future_bound fun m hm => (abs_sub_le_iff.mp (nxt j m hm)).1).trans hl,
      (future_bound fun m hm => (abs_sub_le_iff.mp (nxt j m hm)).2).trans hl⟩
  have hc : |z.consumption i n - y.consumption i n| ≤ K^3 * u := by
    rcases le_total (growth T y n) (growth T z n) with h | h
    · exact cleared_bound b hz hy n hu (fun j => growth_bound b hb hz hy n j hu h
        (fun hn => (abs_sub_le_iff.mp (prev j hn)).1) (abs_sub_le_iff.mp (fut j)).2) i
    · rw [abs_sub_comm]
      exact cleared_bound b hy hz n hu (fun j => growth_bound b hb hy hz n j hu h
        (fun hn => (abs_sub_le_iff.mp (prev j hn)).2) (abs_sub_le_iff.mp (fut j)).1) i
  have hu4 := mul_le_mul_of_nonneg_right (one_le_pow₀ b.one (n := 4)) hu
  have hu3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b.one (show 3 ≤ 4 by decide)) hu
  have hh : A / 2 * rate K ^ T.depth n = 2 * K ^ 4 * u := by
    calc
      _ = (A * rate K ^ T.depth n)/2 := by ring
      _ = _ := by rw [← heq]; unfold rate; ring
  rw [hh]
  refine ⟨by linarith only [hc,hu4,hu3,hu],?_⟩
  rw [Z_split hz,Z_split hy,add_sub_add_comm]
  have hl := (b.lip i _ _ (range_c hz hb i n) _ (range_c hy hb i n)).trans
    (mul_le_mul_of_nonneg_left hc hk.le)
  exact (abs_add_le _ _).trans (by nlinarith only [hl,fut i,hu4])


open Filter Topology

theorem consumption_eq (b : Bounds M K) (hb : M.beta ≤ 1/2) (hsmall : M.beta * rate K ^ 2 ≤ 1)
    (hz : InnerConfiguration M T μ z) (hy : InnerConfiguration M T μ y) :
    z.consumption = y.consumption := by
  let U := fun i => surplusCap M i / (1-M.beta)
  have up (i : H) : 0 ≤ U i := (div_pos (surplusCap_pos M i) (sub_pos.mpr M.beta_lt_one)).le
  let A := K + ∑ i, U i
  have hp : 0 ≤ ∑ i, U i := Finset.sum_nonneg (fun i _ => up i)
  have hk : 0 ≤ K := zero_le_one.trans b.one
  have ha : 0 ≤ A := add_nonneg hk hp
  have init : Estimate M T z y K A := by
    intro n i
    have ea : A ≤ A * rate K ^ T.depth n := le_mul_of_one_le_right ha (one_le_pow₀ (rate_one b))
    have ez := ((range_c hz hb i n).2).trans b.cap
    have ey := ((range_c hy hb i n).2).trans b.cap
    have hu : U i ≤ ∑ j, U j := Finset.single_le_sum (fun j _ => up j) (Finset.mem_univ i)
    constructor
    · refine le_trans ?_ ea
      unfold A
      exact abs_sub_le_iff.mpr ⟨by linarith [hy.consumption_pos i n],by linarith [hz.consumption_pos i n]⟩
    · have bound : U i ≤ A := hu.trans (le_add_of_nonneg_left hk)
      refine le_trans (abs_sub_le_iff.mpr ⟨?_,?_⟩) (bound.trans ea)
      · exact (sub_le_self _ (Z_nonneg hy i n)).trans (Z_bound hz i n)
      · exact (sub_le_self _ (Z_nonneg hz i n)).trans (Z_bound hy i n)
  have shrink (r : ℕ) : Estimate M T z y K (A * (1/2)^r) := by
    induction r with
    | zero => simpa using init
    | succ r ih =>
      rw [pow_succ,← mul_assoc,mul_one_div]
      exact contract b hb hsmall hz hy (by positivity) ih
  funext i n
  have lim : Tendsto (fun r : ℕ => A * (1/2)^r * rate K ^ T.depth n) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul A).mul_const (rate K ^ T.depth n)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' lim (fun r => (shrink r n i).1)))

theorem free_agent (hz : InnerConfiguration M T μ z) (n : J) :
    ∃ i, nodeQ M T z n i = incomingQ M T μ z i n := by
  by_contra! h
  have hw (i : H) : infiniteWealth M T i z.price (z.consumption i) n = 0 :=
    (mul_eq_zero.mp (hz.complementarity i n)).resolve_left (sub_ne_zero.mpr (h i).symm)
  have ep := sum_wealth_eq_dividendValue M T hz n
  rw [dividendValue_split M T hz n] at ep
  simp only [hw,Finset.sum_const_zero] at ep
  exact (add_pos_of_pos_of_nonneg (mul_pos (hz.price_pos n) (M.pledgeable_sum_pos (T.shock n)))
    (Finset.sum_nonneg (fun j _ => dividendValue_nonneg M T hz j))).ne ep

private theorem price_le (hz : InnerConfiguration M T μ z) (hy : InnerConfiguration M T μ y)
    (hc : z.consumption = y.consumption) (n : J)
    (e : n ≠ T.root → z.price (T.parent n) = y.price (T.parent n)) :
    z.price n ≤ y.price n := by
  obtain ⟨i,h⟩ := free_agent hz n
  have eq : incomingQ M T μ z i n = incomingQ M T μ y i n := by
    by_cases hn : n = T.root
    · simp [incomingQ,hn]
    · simp [incomingQ,hn,nodeQ,hc,e hn]
  have hq := (hy.multiplier_drop i n).trans_eq (h.trans eq).symm
  rw [nodeQ,nodeQ,hc,div_le_div_iff₀ (hy.price_pos _) (hz.price_pos _)] at hq
  exact le_of_mul_le_mul_left hq (mul_pos (utilityWeight_pos M T i n)
    (Real.rpow_pos_of_pos (hy.consumption_pos i n) _))

theorem unique (b : Bounds M K) (hb : M.beta ≤ 1/2) (hsmall : M.beta * rate K ^ 2 ≤ 1)
    (hz : InnerConfiguration M T μ z) (hy : InnerConfiguration M T μ y) : z = y := by
  have hc := consumption_eq b hb hsmall hz hy
  have price (d : ℕ) (n : J) (hd : T.depth n ≤ d) : z.price n = y.price n := by
    induction d generalizing n with
    | zero =>
      have hn : n = T.root := T.depth_eq_zero n (by omega)
      exact le_antisymm (price_le hz hy hc n (by simp [hn])) (price_le hy hz hc.symm n (by simp [hn]))
    | succ d ih =>
      have e (hn : n ≠ T.root) := ih (T.parent n) (by have := T.depth_parent n hn; omega)
      exact le_antisymm (price_le hz hy hc n e) (price_le hy hz hc.symm n (fun hn => (e hn).symm))
  have hp : z.price = y.price := funext fun n => price (T.depth n) n le_rfl
  cases z
  cases y
  simp_all

end MarkovEquilibrium.Revision.Impatient
