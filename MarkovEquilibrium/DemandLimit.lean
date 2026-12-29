import MarkovEquilibrium.DemandBudget

/-!
# Theorem 1, simultaneous diagonal limit of finite markets

Convergence holds in every subtree budget and every ordinary budget. The
price lower bound is only eventual at each fixed history, since prices are
padded by zero outside each finite market.
-/

noncomputable section
open scoped BigOperators
open Classical Filter Topology
namespace MarkovEquilibrium.FiniteLimit
open Model FinitePrimitives FiniteTruncation Continuation TreeProbability
open ContinuationAccounting ContinuationTails PrimitiveBounds UniformTightness

variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable {M : Economy H S} {T : EventTree M J}
variable {K : ℕ} {μ : H → ℝ} {z : AllocationPrices H J}

section Convergence
variable {m U : ℝ} {k : ℕ → ℕ} {u : ℕ → H → ℝ}
variable {a : ℕ → AllocationPrices H J}
variable (ha : ∀ i, Cut M T (k i) (u i) (a i))
variable (hm : 0 < m) (hlo : ∀ i h, m ≤ u i h)
variable (hp : ∀ n, Tendsto (fun i => (a i).price n) atTop (𝓝 (z.price n)))
variable (hc : ∀ h n, Tendsto (fun i => (a i).consumption h n) atTop (𝓝 (z.consumption h n)))

include ha hm hlo hp hc in
theorem signed_value_limit (h : H) (e : J → ℝ) (he : ∀ n, 0 ≤ e n)
    (he' : ∀ n, e n ≤ M.resources (T.shock n)) (P : J → Prop) :
    Tendsto (fun i => ∑' n, if P n then (a i).price n * ((a i).consumption h n - e n) else 0)
      atTop (𝓝 (∑' n, if P n then z.price n * (z.consumption h n - e n) else 0)) := by
  let f (i : ℕ) (n : J) := if P n then (a i).price n * ((a i).consumption h n - e n) else 0
  let g (n : J) := if P n then z.price n * (z.consumption h n - e n) else 0
  have hpoint (n : J) : Tendsto (fun i => f i n) atTop (𝓝 (g n)) := by
    dsimp only [f, g]
    split_ifs
    · exact (hp n).mul ((hc h n).sub tendsto_const_nhds)
    · exact tendsto_const_nhds
  have hbound (i : ℕ) (n : J) :
      ‖f i n‖ ≤ (a i).price n * M.resources (T.shock n) := by
    have hp' := (ha i).price_nonneg n
    have hc' := (ha i).consumption_le_resources h n
    have hc0 := (ha i).consumption_pos h n
    have hd : |(a i).consumption h n - e n| ≤ M.resources (T.shock n) :=
      abs_le.mpr ⟨by linarith [he' n], by linarith [he n]⟩
    unfold f
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp']
      exact mul_le_mul_of_nonneg_left hd hp'
    · simpa using mul_nonneg hp' (resources_nonneg M (T.shock n))
  have hsum (i : ℕ) : Summable (fun n => ‖f i n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (hbound i) (ha i).finite_present_value
  have htotal (i : ℕ) : (∑' n, ‖f i n‖) ≤ pvTail M m 0 :=
    (Summable.tsum_le_tsum (hbound i) (hsum i) (ha i).finite_present_value).trans
      ((ha i).cut_pv_bound hm (hlo i))
  refine (tendsto_tsum_of_uniform_tails hpoint hsum htotal ?_).2
  intro ε hε
  obtain ⟨d, hd⟩ := ((tendsto_order.mp (pvTail_tendsto M m)).2 ε hε).exists
  refine ⟨levelCutoff M T d, fun i => ?_⟩
  exact (Summable.tsum_le_tsum (fun n : {n // n ∉ levelCutoff M T d} => hbound i n)
    ((hsum i).subtype _) ((ha i).finite_present_value.subtype _)).trans
    (((ha i).cut_pv_tail hm (hlo i) d).trans hd.le)

include ha hm hlo hp hc in
theorem signed_budget_limit (h : H) :
    Tendsto (fun i => signedBudget M T (a i) h) atTop (𝓝 (signedBudget M T z h)) := by
  have he0 (j : H) (n : J) : 0 ≤ M.endowment j (T.shock n) :=
    add_nonneg (M.floor_pos _ _).le (M.pledgeable_nonneg _ _)
  have he' (n : J) : M.endowment h (T.shock n) ≤ M.resources (T.shock n) :=
    Finset.single_le_sum (fun j _ => he0 j n) (Finset.mem_univ h)
  simpa only [signedBudget, if_true] using signed_value_limit ha hm hlo hp hc h
    (fun n => M.endowment h (T.shock n)) (he0 h) he' (fun _ => True)

include ha hm hlo hp hc in
theorem cut_limit (hU : 0 < U) (hhi : ∀ i h, u i h ≤ U) (hk : Tendsto k atTop atTop)
    (hu : ∀ h, Tendsto (fun i => u i h) atTop (𝓝 (μ h))) : InnerConfiguration M T μ z := by
  have hμ₀ : ∀ h, 0 < μ h := fun h => hm.trans_le
    (ge_of_tendsto' (hu h) (fun i => hlo i h))
  have hp₀ (n : J) : 0 < z.price n := by
    letI := households_nonempty M T
    let j : H := Classical.arbitrary H
    apply lt_of_lt_of_le (div_pos (mul_pos (utilityWeight_pos M T j n)
      (Real.rpow_pos_of_pos (resourceCap_pos M) (-M.gamma j))) hU)
    apply ge_of_tendsto (hp n)
    filter_upwards [hk.eventually (eventually_ge_atTop (T.depth n))] with i hi
    apply (div_le_iff₀ hU).mpr
    exact ((ha i).price_lower j n hi).trans (mul_le_mul_of_nonneg_left (hhi i j)
      ((ha i).price_nonneg n))
  have hc₀ (h : H) (n : J) : 0 < z.consumption h n := by
    apply (uniformConsumptionFloor_pos M h).trans_le
    apply ge_of_tendsto (hc h n)
    filter_upwards [hk.eventually (eventually_ge_atTop (T.depth n))] with i hi
    exact (ha i).consumption_floor h n hi
  have hq := nodeQ_tendsto (M := M) (T := T) hp hc hp₀ hc₀
  have hi : ∀ h n, Tendsto (fun i => incomingQ M T (u i) (a i) h n)
      atTop (𝓝 (incomingQ M T μ z h n)) := by
    intro h n
    unfold incomingQ
    split_ifs
    · exact hu h
    · exact hq h (T.parent n)
  have hw (h : H) (v : J) :
      Tendsto (fun i => infiniteWealth M T h (a i).price ((a i).consumption h) v)
        atTop (𝓝 (infiniteWealth M T h z.price (z.consumption h) v)) :=
    signed_value_limit ha hm hlo hp hc h (fun n => M.floor h (T.shock n))
      (fun n => (M.floor_pos h _).le) (fun n => floor_le_resources M h _) (T.toRootedTree.Ancestor v)
  refine ⟨hμ₀, hp₀, hc₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hf : Tendsto (fun i => ∑ h, (a i).consumption h n)
        atTop (𝓝 (∑ h, z.consumption h n)) :=
      tendsto_finset_sum Finset.univ (fun h _ => hc h n)
    have heq : (fun i => ∑ h, (a i).consumption h n) =
        (fun _ : ℕ => M.resources (T.shock n)) :=
      funext (fun i => (ha i).clearing n)
    rw [heq] at hf
    exact tendsto_nhds_unique hf tendsto_const_nhds
  · exact (summable_limit_of_uniform_bound
      (fun i n => mul_nonneg ((ha i).price_nonneg n) (resources_nonneg M (T.shock n)))
      (fun n => (hp n).mul_const (M.resources (T.shock n)))
      (fun i => (ha i).finite_present_value)
      (fun i => (ha i).cut_pv_bound hm (hlo i))).2.1
  · intro h n
    exact ge_of_tendsto' (hw h n) (fun i => (ha i).wealth_nonneg h n)
  · intro h n
    exact le_of_tendsto_of_tendsto' (hq h n) (hi h n) (fun i => (ha i).multiplier_drop h n)
  · intro h n
    have hcomp := ((hi h n).sub (hq h n)).mul (hw h n)
    have heq : (fun i =>
        (incomingQ M T (u i) (a i) h n - nodeQ M T (a i) n h) *
          infiniteWealth M T h (a i).price ((a i).consumption h) n) =
        (fun _ : ℕ => (0 : ℝ)) := funext (fun i => (ha i).complementarity h n)
    rw [heq] at hcomp
    exact tendsto_nhds_unique hcomp tendsto_const_nhds
end Convergence

/-- Every sequence of finite clearings with incoming multipliers in a
common positive compact interval has a subsequential inner limit. Its
ordinary budgets are limits of the finite budget residuals. -/
theorem diagonal_clearing {m U : ℝ} (hm : 0 < m) (hU : 0 < U)
    {u : ℕ → H → ℝ} {a : ℕ → AllocationPrices H J}
    (ha : ∀ i, Cut M T i (u i) (a i)) (hbox : ∀ i h, m ≤ u i h ∧ u i h ≤ U) :
    ∃ (μ : H → ℝ) (z : AllocationPrices H J) (k : ℕ → ℕ), StrictMono k ∧
      InnerConfiguration M T μ z ∧
      (∀ h, Tendsto (fun i => u (k i) h) atTop (𝓝 (μ h))) ∧
      ∀ h, Tendsto (fun i => signedBudget M T (a (k i)) h) atTop (𝓝 (signedBudget M T z h)) := by
  let x : ℕ → Coordinates H J := fun i => (u i, (a i).price, (a i).consumption)
  let boxμ : Set (H → ℝ) := {v | ∀ h, v h ∈ Set.Icc m U}
  let boxp : Set (J → ℝ) := {p | ∀ n, p n ∈ Set.Icc 0 (priceCap M m)}
  let boxc : Set (H → J → ℝ) :=
    {c | ∀ h n, c h n ∈ Set.Icc 0 (M.resources (T.shock n))}
  have hboxμ : IsCompact boxμ := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hboxp : IsCompact boxp := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hboxc : IsCompact boxc :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_Icc))
  have hmem (i : ℕ) : x i ∈ boxμ ×ˢ boxp ×ˢ boxc :=
    ⟨hbox i,
      fun n => ⟨(ha i).price_nonneg n, (ha i).cut_price_upper hm (fun h => (hbox i h).1) n⟩,
      fun h n => ⟨((ha i).consumption_pos h n).le, (ha i).consumption_le_resources h n⟩⟩
  obtain ⟨x₀, _, k, hk, hx⟩ := (hboxμ.prod (hboxp.prod hboxc)).tendsto_subseq hmem
  have hu : ∀ h, Tendsto (fun i => u (k i) h) atTop (𝓝 (x₀.1 h)) :=
    tendsto_pi_nhds.mp ((continuous_fst.tendsto x₀).comp hx)
  have hp : ∀ n, Tendsto (fun i => (a (k i)).price n) atTop (𝓝 (x₀.2.1 n)) :=
    tendsto_pi_nhds.mp ((continuous_fst.comp continuous_snd).tendsto x₀ |>.comp hx)
  have hc : ∀ h n, Tendsto (fun i => (a (k i)).consumption h n) atTop (𝓝 (x₀.2.2 h n)) :=
    fun h => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      ((continuous_snd.comp continuous_snd).tendsto x₀ |>.comp hx) h)
  have hz := cut_limit (z := (Coordinates.allocation x₀)) (fun i => ha (k i)) hm (fun i h => (hbox (k i) h).1)
      hp hc hU (fun i h => (hbox (k i) h).2) hk.tendsto_atTop hu
  exact ⟨x₀.1, (Coordinates.allocation x₀), k, hk, hz, hu,
    signed_budget_limit (z := (Coordinates.allocation x₀)) (fun i => ha (k i)) hm
      (fun i h => (hbox (k i) h).1) hp hc⟩

variable (M T)

/-- Theorem 1, Step 2. The only additional input is a generic Brouwer
fixed-point principle in each finite dimension. -/
theorem inner_exists_of_brouwer (hfp : ∀ k, PriceBrouwer (Node M T k) H)
    (μ : H → ℝ) (hμ : ∀ h, 0 < μ h) : ∃ z, InnerConfiguration M T μ z := by
  letI := households_nonempty M T
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ μ Finset.univ_nonempty
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ μ Finset.univ_nonempty
  choose a ha using fun k => fixed_cut_of_brouwer M T k (hfp k) μ hμ
  obtain ⟨μ', z, k, _, hz, hlim, _⟩ :=
    diagonal_clearing (u := fun _ => μ) (hμ i) (hμ j) ha
      (fun _ h => ⟨hmin h (Finset.mem_univ h), hmax h (Finset.mem_univ h)⟩)
  have he : μ' = μ := funext fun h => tendsto_nhds_unique (hlim h) tendsto_const_nhds
  exact ⟨z, he ▸ hz⟩

/-- Theorem 1, Step 6. Simultaneously solve all ordinary budgets and all
infinite KKT conditions. This argument does not require γ ≤ 2. -/
theorem budget_inner_exists_of_brouwer (hfp : ∀ k, PriceBrouwer (Node M T k) H) :
    ∃ μ z, InnerConfiguration M T μ z ∧
      ∀ h, (∑' n, z.price n * (z.consumption h n - M.endowment h (T.shock n))) = 0 := by
  obtain ⟨U, hU, he⟩ := balanced_cuts_of_brouwer M T hfp
  choose u a ha hbox hbudget using he
  obtain ⟨μ, z, k, _, hz, _, hlim⟩ :=
    diagonal_clearing (by norm_num : (0 : ℝ) < 1/2) hU ha hbox
  refine ⟨μ, z, hz, ?_⟩
  intro h
  have hseq : (fun i => signedBudget M T (a (k i)) h) = fun _ : ℕ => (0 : ℝ) :=
    funext fun i => hbudget (k i) h
  have ht := hlim h
  rw [hseq] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end MarkovEquilibrium.FiniteLimit
