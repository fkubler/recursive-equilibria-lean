import MarkovEquilibrium.Revision.BoundaryLimit

/-! Theorem 1(c), including the boundary. -/
noncomputable section
open scoped BigOperators Topology
open Filter Classical
namespace MarkovEquilibrium.Revision.Boundary
open Model Continuation UniformTightness PrimitiveBounds FiniteTruncation
  TruncationBridge FinitePrimitives InfiniteUniqueness
variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable {M : Economy H S} {T : EventTree M J} {μ : H → ℝ}
variable {z w : AllocationPrices H J}

variable [Nonempty H]

/-- The pointwise form of (10), equivalent to the maximum over households
and minimum over shocks for nonempty finite sets. -/
def Condition10 (M : Economy H S) : Prop :=
  ∀ h s, M.gamma h ≤ 2 / (1 - Real.sqrt (M.slack s / M.resources s))

theorem choose_power (h : Condition10 M) :
    ∃ q : ℝ, 1/2 ≤ q ∧ q ≤ 1 ∧ (∀ i, 1-q ≤ 1/M.gamma i) ∧
      ∀ s, (2*q-1)^2 * M.resources s ≤ M.slack s := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => 1-1/M.gamma i) Finset.univ_nonempty
  let q := max (1/2) (1-1/M.gamma j)
  refine ⟨q, le_max_left _ _,max_le (by norm_num)
    (sub_le_self _ (one_div_pos.mpr (M.gamma_pos j)).le),?_,?_⟩
  · intro i
    have hq : 1-1/M.gamma i ≤ q := (hj i (Finset.mem_univ i)).trans (le_max_right _ _)
    linarith
  intro s
  have hs : 0 < M.slack s := M.pledgeable_sum_pos s
  have he : 0 < ∑ i, M.floor i s := Finset.sum_pos
    (fun i _ => M.floor_pos i s) Finset.univ_nonempty
  have hω : 0 < M.resources s := hs.trans_le (ContinuationAccounting.slack_le_resources M s)
  have hd : M.slack s < M.resources s := by
    linarith only [ContinuationAccounting.resources_sub_floor_sum M s,he]
  let x := Real.sqrt (M.slack s/M.resources s)
  have hx : x^2 = M.slack s/M.resources s := Real.sq_sqrt (div_pos hs hω).le
  have hx' : x < 1 := by nlinarith [(div_lt_one hω).mpr hd]
  have hh : M.gamma j * (1-x) ≤ 2 := (le_div_iff₀ (sub_pos.mpr hx')).mp (h j s)
  have hu : q ≤ (1+x)/2 := by
    apply max_le
    · linarith [show 0 ≤ x from Real.sqrt_nonneg _]
    · have h' : (1-x)/2 ≤ 1/M.gamma j := (le_div_iff₀ (M.gamma_pos j)).mpr (by linarith)
      linarith
  have hl : 1/2 ≤ q := le_max_left _ _
  apply (le_div_iff₀ hω).mp
  rw [← hx]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem prices_unique (hz : InnerConfiguration M T μ z) (hw : InnerConfiguration M T μ w)
    {q : ℝ} (hq : 1/2 < q) (hq' : q ≤ 1) (hσ : ∀ i, 1-q ≤ 1/M.gamma i)
    (hs : ∀ s, (2*q-1)^2 * M.resources s ≤ M.slack s) :
    z.price = w.price := by
  have hq0 : 0 < q := by linarith
  obtain ⟨A,hA,hb⟩ := uniform_ratio M
  let ρ := fun s => loss q (gain q A) (M.resources s) (∑ h, M.floor h s)
  have hρ (s : S) : 0 < ρ s := by
    have he : 0 < ∑ i, M.floor i s := Finset.sum_pos
      (fun i _ => M.floor_pos i s) Finset.univ_nonempty
    unfold ρ loss
    linarith only [hs s,ContinuationAccounting.resources_sub_floor_sum M s,
      mul_pos (gain_pos hq hA) he]
  let F := economy M T μ hz.mu_pos
  let x : ∀ K, PriceDomain (Node M T K) :=
    fun K => ⟨fun n => z.price n.val,fun n => hz.price_pos n.val⟩
  let y : ∀ K, PriceDomain (Node M T K) :=
    fun K => ⟨fun n => w.price n.val,fun n => hw.price_pos n.val⟩
  let c := fun K => demand (F K) (x K)
  let d := fun K => demand (F K) (y K)
  choose ν hc using fun K => demand_has_kkt (F K) (x K)
  choose ξ hd using fun K => demand_has_kkt (F K) (y K)
  let r : ∀ K, Node M T K → ℝ := fun K n =>
    ((z.price n.val)^q - (w.price n.val)^q) *
      ((z.price n.val)^(1-q) * (M.resources (T.shock n.val) - ∑ h, c K h n) -
        (w.price n.val)^(1-q) * (M.resources (T.shock n.val) - ∑ h, d K h n))
  have henergy : ∀ K,
      (∑ n : Node M T K, ρ (T.shock n.val) *
        (Real.sqrt (z.price n.val) - Real.sqrt (w.price n.val)) ^ 2) ≤
      ∑ n : Node M T K, r K n := by
    intro K
    have hb' : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ h i,
        demand (F K) (path (x K) (y K) q t) h i ≤ A * (F K).floor h i :=
      fun t ht h i => (mixed_demand_bound hz hw K q t hq0 ht h i).trans (hb h (T.shock i.val))
    have hdK (i : Node M T K) : (2*q-1)^2 * (F K).resources i ≤
        (F K).resources i - ∑ h, (F K).floor h i :=
      (hs (T.shock i.val)).trans_eq (ContinuationAccounting.resources_sub_floor_sum M _).symm
    exact (lemma5 (F K) (x K) (y K) q A hq hσ hdK hA hb').2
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
    have hscalar := ((hrp.const_mul ((z.price n)^(1-q))).sub
      (hrq.const_mul ((w.price n)^(1-q)))).const_mul
      ((z.price n)^q - (w.price n)^q)
    simp only [mul_zero, sub_self] at hscalar
    apply hscalar.congr'
    filter_upwards [eventually_ge_atTop (T.depth n)] with K hK
    have hn := (mem_truncationSet_iff M T K n).mpr hK
    simp only [extendFinite, dif_pos hn, r]
  have hbound : ∀ K (n : Node M T K), ‖r K n‖ ≤
      2 * residualCap M * (z.price n.val + w.price n.val) := by
    intro K n
    have hh := residual_bound (hz.price_pos n.val) (hw.price_pos n.val)
      (finite_residual_abs_bound hz K (c K) (ν K) (hc K) n)
      (finite_residual_abs_bound hw K (d K) (ξ K) (hd K) n) hq0.le hq'
    simpa only [r, Real.norm_eq_abs] using hh
  have heq : (fun n => Real.sqrt (z.price n)) = (fun n => Real.sqrt (w.price n)) := by
    apply eq_of_finite_energy_dominated_limit (truncationSet M T)
      (fun n => ρ (T.shock n))
      (fun n => Real.sqrt (z.price n)) (fun n => Real.sqrt (w.price n))
      r (fun n => 2 * residualCap M * (z.price n + w.price n))
    · intro n
      exact (eventually_ge_atTop (T.depth n)).mono
        (fun K hK => (mem_truncationSet_iff M T K n).mpr hK)
    · exact fun n => hρ (T.shock n)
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


/-- Infinite continuation uniqueness under (10), from the primitives. -/
theorem inner_unique (h : Condition10 M) (hz : InnerConfiguration M T μ z)
    (hw : InnerConfiguration M T μ w) : z = w := by
  obtain ⟨q,hq,hq',hσ,hs⟩ := choose_power h
  rcases hq.eq_or_lt with e | hq
  · apply PaperPolicy.unique M T _ hz hw
    intro i
    have hh : 1/2 ≤ 1/M.gamma i := by linarith [hσ i]
    linarith [(le_div_iff₀ (M.gamma_pos i)).mp hh]
  have hp := prices_unique hz hw hq hq' hσ hs
  choose c ν hc using (fun K => finiteKKT_exists (economy M T μ hz.mu_pos K)
    (⟨fun n => z.price n.val, fun n => hz.price_pos n.val⟩ : PriceDomain (Node M T K)))
  have hd : ∀ K, FiniteKKT (economy M T μ hw.mu_pos K)
      (fun n => w.price n.val) (c K) (ν K) := by
    intro K
    simpa only [hp] using hc K
  have he : z.consumption = w.consumption := by
    funext i n
    exact tendsto_nhds_unique (finite_consumption_tendsto hz c ν hc i n)
      (finite_consumption_tendsto hw c ν hd i n)
  cases z
  cases w
  simp_all

theorem inner_exists_unique (M : Economy H S) (T : EventTree M J) (h : Condition10 M)
    (μ : H → ℝ) (hμ : ∀ i, 0 < μ i) : ∃! z, InnerConfiguration M T μ z := by
  obtain ⟨z,hz⟩ := Paper.inner_exists M T μ hμ
  exact ⟨z,hz,fun _ hy => inner_unique h hy hz⟩

open Paper MarkovPolicy Statements PaperCE TreeIsomorphism
variable (M) [TopologicalSpace S] [DiscreteTopology S]

/-- Theorem 1(c). One continuous policy for all divisions, initial shocks,
event trees, and competitive equilibria. -/
theorem theorem1c_uniform (hg : Condition10 M) :
    ∃ P : StateSpace H S → ObservationSpace H, Continuous P ∧
      (∀ x, ValidObservation (P x)) ∧
      ∀ N : Economy H S, SameAggregate M N → ∀ {K : Type*} [Countable K],
        ∀ (T : EventTree N K) z, Equilibrium N T z → Represents N T P z := by
  let R := CanonicalTree.tree M
  let hex := fun s => inner_exists M (R s)
  have hu : ∀ s, ∀ {μ : H → ℝ} {z z' : AllocationPrices H ℕ},
      InnerConfiguration M (R s) μ z → InnerConfiguration M (R s) μ z' → z = z' :=
    fun _ => inner_unique hg
  refine ⟨policy M R hex, continuous_policy_of_unique M R hex hu,policy_valid M R hex,?_⟩
  intro N h K _ T z he n
  have hz := (equilibrium_iff N T).mp he
  let w : IncomingWeights (H := H) :=
    ⟨nodeWeights N T z (T.parent n), Regularity.ce_nodeWeights_valid_from_primitives N T hz (T.parent n)⟩
  let U := R (T.shock n)
  have hr : (h.tree U).shock (h.tree U).root = T.shock n := CanonicalTree.root_shock M _
  have hl := ce_normalizedRestrictionTo_inner N T (h.tree U) hz n hr
  have hs := selectedInner_spec M U (hex (T.shock n)) (weightsToMultiplier w)
  have e := hu (T.shock n) (h.inner U hl) hs
  have ho := ce_normalizedRestrictionTo_observation N T (h.tree U) hz n hr
  rw [h.obs,e] at ho
  exact ⟨w.property,ho.symm⟩

end MarkovEquilibrium.Revision.Boundary
