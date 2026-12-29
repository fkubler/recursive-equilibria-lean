import MarkovEquilibrium.Revision.BoundaryPolicy

/-! Appendix C.3. Summation by parts with a dominated terminal remainder. -/
noncomputable section
open scoped Topology
open Classical Filter
namespace MarkovEquilibrium.Revision.Hyperbolic
open Model Continuation PrimitiveBounds FiniteTruncation TruncationBridge
  InfiniteUniqueness TruncationPrimitives

section Finite
variable {N : Type*} [Fintype N]

theorem telescope (T : RootedTree N) (μ γ : ℝ) (a e p c Q W F p' c' Q' W' F' : N → ℝ)
    (h : LocalKKT T μ γ a e p c Q W F)
    (h' : LocalKKT T μ γ a e p' c' Q' W' F') :
    (∑ i, (1-Real.sqrt (Q i/Q' i))*(p i*(c i-e i))) ≤
      ∑ i, Real.sqrt (Q i/Q' i)*F i := by
  let R := fun i => Real.sqrt (Q i/Q' i)
  let f := fun i => 1-R i
  have hi (i : N) : (f i - if i = T.root then 0 else f (T.parent i))*W i ≤ 0 := by
    rcases (h.wealth_nonneg i).eq_or_lt with hi | hi
    · rw [← hi,mul_zero]
    have he := sub_eq_zero.mp ((mul_eq_zero.mp (h.complementary i)).resolve_right hi.ne')
    have he' := h'.q_le i
    apply mul_nonpos_of_nonpos_of_nonneg _ hi.le
    apply sub_nonpos.mpr
    dsimp [f,R]
    unfold incoming at he he'
    split_ifs at he he' ⊢ with hr
    · have hge : 1 ≤ Q i/Q' i := (one_le_div (h'.q_pos i)).mpr (he'.trans_eq he)
      exact sub_nonpos.mpr (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hge)
    · apply sub_le_sub_left
      apply Real.sqrt_le_sqrt
      rw [he]
      exact div_le_div_of_nonneg_left (h.q_pos i).le (h'.q_pos i) he'
  have hw : (∑ i, f i * (W i - ∑ m ∈ TruncationPrimitives.children T i, W m)) ≤ 0 := by
    rw [weighted_divergence]
    exact Finset.sum_nonpos (fun i _ => hi i)
  apply sub_nonpos.mp
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum ?_) hw
  intro i _
  change f i*(p i*(c i-e i))-R i*F i ≤ _
  rw [h.accounting]
  dsimp [f]
  linarith only [h.inflow_nonneg i]

end Finite
variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable {M : Economy H S} {T : EventTree M J} {μ : H → ℝ}
variable {z w : AllocationPrices H J}

def ratio (M : Economy H S) (T : EventTree M J) (z w : AllocationPrices H J)
    (h : H) (n : J) := Real.sqrt (nodeQ M T z n h / nodeQ M T w n h)

def flow (M : Economy H S) (T : EventTree M J) (z w : AllocationPrices H J)
    (h : H) (n : J) := (1-ratio M T z w h n) *
      (z.price n * (z.consumption h n - M.floor h (T.shock n)))

def remTerm (M : Economy H S) (T : EventTree M J) (z w : AllocationPrices H J)
    (h : H) (K : ℕ) (n : Node M T K) :=
  ratio M T z w h n.val * omittedChildrenFlow M T K
    (infiniteWealth M T h z.price (z.consumption h)) n

theorem flow_le (hz : InnerConfiguration M T μ z) (hw : InnerConfiguration M T μ w)
    (h : H) (K : ℕ) :
    (∑ n : Node M T K, flow M T z w h n.val) ≤ ∑ n : Node M T K, remTerm M T z w h K n :=
  telescope (tree M T K) _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (inner_to_local M T hz K h) (inner_to_local M T hw K h)

theorem ratio_eq (hz : InnerConfiguration M T μ z) (hw : InnerConfiguration M T μ w)
    {b : ℝ} (h : H) (hg : M.gamma h = 2*b) (n : J) :
    ratio M T z w h n =
    Real.sqrt (w.price n)/Real.sqrt (z.price n) *
      ((w.consumption h n)^b / (z.consumption h n)^b) := by
  have hu := utilityWeight_pos M T h n
  have hp := hz.price_pos n
  have hp' := hw.price_pos n
  have hc := hz.consumption_pos h n
  have hc' := hw.consumption_pos h n
  apply Real.sqrt_eq_iff_eq_sq (div_nonneg (inner_nodeQ_pos hz h n).le
    (inner_nodeQ_pos hw h n).le) (by positivity) |>.mpr
  have he (u : ℝ) (hu : 0 < u) : Real.rpow u (-M.gamma h) = ((u^b)^2)⁻¹ := by
    change u ^ (-M.gamma h) = _
    rw [hg,Real.rpow_neg hu.le,← Real.rpow_two,← Real.rpow_mul hu.le,mul_comm b]
  rw [nodeQ,nodeQ,he _ hc,he _ hc',mul_pow,div_pow,div_pow,
    Real.sq_sqrt hp.le,Real.sq_sqrt hp'.le]
  field_simp [hu.ne',hp.ne',hp'.ne', (Real.rpow_pos_of_pos hc b).ne',
    (Real.rpow_pos_of_pos hc' b).ne']
  ring

theorem omitted_bound (hz : InnerConfiguration M T μ z) (h : H) (K : ℕ) (n : Node M T K) :
    omittedChildrenFlow M T K (infiniteWealth M T h z.price (z.consumption h)) n ≤
      z.price n.val * (wealthCap M h + resourceCap M) := by
  have hh := restricted_wealth_accounting M T hz K h n
  have hs := Finset.sum_nonneg (s := FiniteTruncation.children M T K n)
    (fun i _ => hz.wealth_nonneg h i.val)
  have ha := inner_wealth_price_bound hz h n.val
  have he := (floor_le_resources M h (T.shock n.val)).trans (resources_le_cap M _)
  have hp := hz.price_pos n.val
  linarith only [hh,hs,ha,mul_le_mul_of_nonneg_left he hp.le,
    mul_pos hp (hz.consumption_pos h n.val)]

theorem rem_bound (hz : InnerConfiguration M T μ z) (hw : InnerConfiguration M T μ w)
    {b : ℝ} (hb : 0 < b) (h : H) (hg : M.gamma h = 2*b) (K : ℕ) (n : Node M T K) :
    ‖remTerm M T z w h K n‖ ≤
      (z.price n.val + w.price n.val) * (((resourceCap M)^b / (uniformConsumptionFloor M h)^b) *
      (wealthCap M h + resourceCap M)) := by
  let a := z.price n.val
  let d := w.price n.val
  have ha : 0 < a := hz.price_pos _
  have hd : 0 < d := hw.price_pos _
  have hx : Real.sqrt d / Real.sqrt a * a ≤ a + d := by
    have he : Real.sqrt d / Real.sqrt a * a = Real.sqrt d * Real.sqrt a := by
      rw [← Real.sq_sqrt ha.le, Real.sqrt_sq (Real.sqrt_nonneg _)]
      field_simp [(Real.sqrt_pos.mpr ha).ne']
      rw [mul_assoc,← sq,Real.sq_sqrt ha.le]
    rw [he]
    nlinarith [Real.sq_sqrt ha.le,Real.sq_sqrt hd.le,sq_nonneg (Real.sqrt d - Real.sqrt a)]
  have hU := resourceCap_pos M
  have hC := wealthCap_pos M h
  have hm := uniformConsumptionFloor_pos M h
  have hc := hz.consumption_pos h n.val
  have hc' := hw.consumption_pos h n.val
  have hr : (w.consumption h n.val)^b/(z.consumption h n.val)^b ≤
      (resourceCap M)^b/(uniformConsumptionFloor M h)^b :=
    div_le_div₀ (Real.rpow_pos_of_pos hU _).le (Real.rpow_le_rpow hc'.le
      ((hw.consumption_le_resources h n.val).trans (resources_le_cap M _)) hb.le)
      (Real.rpow_pos_of_pos hm _)
      (Real.rpow_le_rpow hm.le (inner_consumption_uniform_lower hz h n.val) hb.le)
  have hnon : 0 ≤ ratio M T z w h n.val := Real.sqrt_nonneg _
  unfold remTerm
  rw [Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg hnon (restricted_terminal_inflow_nonneg M T hz K h n))]
  apply (mul_le_mul_of_nonneg_left (omitted_bound hz h K n) hnon).trans
  rw [ratio_eq hz hw h hg, mul_mul_mul_comm]
  exact mul_le_mul hx (mul_le_mul_of_nonneg_right hr (add_pos hC hU).le)
    (by positivity) (add_pos ha hd).le

theorem rem_tends (hz : InnerConfiguration M T μ z) (hw : InnerConfiguration M T μ w)
    {b : ℝ} (hb : 0 < b) (h : H) (hg : M.gamma h = 2*b) :
    Tendsto (fun K => ∑ n : Node M T K, remTerm M T z w h K n) atTop (𝓝 0) := by
  let R := remTerm M T z w h
  let G := fun n => (z.price n + w.price n) * (((resourceCap M)^b /
    (uniformConsumptionFloor M h)^b) * (wealthCap M h + resourceCap M))
  have hg' : Summable G :=
    ((inner_price_summable hz).add (inner_price_summable hw)).mul_right _
  have hb' : ∀ᶠ K in atTop, ∀ n, ‖extendFinite (truncationSet M T) R K n‖ ≤ G n := by
    apply Filter.Eventually.of_forall
    intro K n
    unfold extendFinite
    split_ifs with hn
    · exact rem_bound hz hw hb h hg K ⟨n,hn⟩
    · rw [norm_zero]
      have hp := hz.price_pos n
      have hp' := hw.price_pos n
      have hU := resourceCap_pos M
      have hC := wealthCap_pos M h
      have hm := uniformConsumptionFloor_pos M h
      unfold G
      positivity
  have hl : ∀ n, Tendsto (fun K => extendFinite (truncationSet M T) R K n)
      atTop (𝓝 0) := by
    intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (T.depth n)] with K hK
    have hn := (mem_truncationSet_iff M T K n).mpr hK.le
    simp only [extendFinite,dif_pos hn,R,remTerm,omittedChildrenFlow_eq_zero M T K _
      (⟨n,hn⟩ : Node M T K) hK,mul_zero]
  simpa only [tsum_extendFinite, tsum_zero] using
    tendsto_tsum_of_dominated_convergence hg' hl hb'

end MarkovEquilibrium.Revision.Hyperbolic
