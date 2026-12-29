import MarkovEquilibrium.DemandTails

/-!
# Theorem 1, finite-horizon ordinary budget equations

We use the translated simplex w_h = ε + v_h, where v is in the standard
simplex. Its total scale is independent of v. The lower face implies a
positive root multiplier uniformly in the horizon.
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

omit [Countable J] in
theorem Cut.nodeQ_le_mu (hz : Cut M T K μ z) (h : H) (n : J) :
    nodeQ M T z n h ≤ μ h := by
  have hind : ∀ k : ℕ, ∀ v, T.depth v ≤ k → nodeQ M T z v h ≤ μ h := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have heq : v = T.root := T.depth_eq_zero v (by omega)
      subst v
      simpa only [incomingQ, if_pos rfl] using hz.multiplier_drop h T.root
    | succ k ih =>
      intro v hv
      by_cases heq : v = T.root
      · subst v
        simpa only [incomingQ, if_pos rfl] using hz.multiplier_drop h T.root
      · have hd := T.depth_parent v heq
        have hstep : nodeQ M T z v h ≤ nodeQ M T z (T.parent v) h := by
          simpa only [incomingQ, if_neg heq] using hz.multiplier_drop h v
        exact hstep.trans (ih (T.parent v) (by omega))
  exact hind (T.depth n) n le_rfl

theorem Cut.price_lower (hz : Cut M T K μ z) (h : H) (n : J) (hn : T.depth n ≤ K) :
    utilityWeight M T h n * resourceCap M ^ (-M.gamma h) ≤ z.price n * μ h := by
  have hp := hz.price_pos n hn
  have hq := (div_le_iff₀ hp).mp (hz.nodeQ_le_mu h n)
  have hc : resourceCap M ^ (-M.gamma h) ≤ (z.consumption h n) ^ (-M.gamma h) :=
    Real.rpow_le_rpow_of_nonpos (hz.consumption_pos h n)
      ((hz.consumption_le_resources h n).trans (resources_le_cap M _))
      (neg_nonpos.mpr (M.gamma_pos h).le)
  rw [mul_comm (z.price n)]
  exact (mul_le_mul_of_nonneg_left hc (utilityWeight_pos M T h n).le).trans hq

def signedBudget (M : Economy H S) (T : EventTree M J) (z : AllocationPrices H J) (h : H) :=
  ∑' n, z.price n * (z.consumption h n - M.endowment h (T.shock n))

omit [Countable J] in
theorem Cut.budget_le_wealth (hz : Cut M T K μ z) (h : H) :
    signedBudget M T z h ≤ infiniteWealth M T h z.price (z.consumption h) T.root := by
  simp only [signedBudget, infiniteWealth, root_ancestor, ↓reduceIte]
  apply Summable.tsum_le_tsum _ (hz.finite_support _) (hz.finite_support _)
  intro n
  apply mul_le_mul_of_nonneg_left _ (hz.price_nonneg n)
  exact sub_le_sub_left (le_add_of_nonneg_right (M.pledgeable_nonneg _ _)) _

def incoming (ε : ℝ) (hε : 0 < ε) (w : stdSimplex ℝ H) : PriceDomain H :=
  ⟨fun h => (ε + w.val h)⁻¹, fun h =>
    inv_pos.mpr (add_pos_of_pos_of_nonneg hε (w.property.1 h))⟩

omit [Fintype S] [Countable J] in
theorem incoming_continuous (ε : ℝ) (hε : 0 < ε) :
    Continuous (incoming (H := H) ε hε) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro h
  exact (continuous_const.add ((continuous_apply h).comp continuous_subtype_val)).inv₀
    (fun w => (add_pos_of_pos_of_nonneg hε (w.property.1 h)).ne')

omit [Fintype S] [Countable J] in
theorem incoming_bounds (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (w : stdSimplex ℝ H) (h : H) :
    1/2 ≤ (incoming ε hε w).val h ∧ (incoming ε hε w).val h ≤ ε⁻¹ := by
  have hw : w.val h ≤ 1 := (Finset.single_le_sum (f := w.val) (fun j _ => w.property.1 j)
    (Finset.mem_univ h)).trans w.property.2.le
  change 1/2 ≤ (ε + w.val h)⁻¹ ∧ (ε + w.val h)⁻¹ ≤ ε⁻¹
  rw [one_div]
  exact ⟨inv_anti₀ (add_pos_of_pos_of_nonneg hε (w.property.1 h)) (by linarith : ε + w.val h ≤ 2),
    inv_anti₀ hε (le_add_of_nonneg_right (w.property.1 h))⟩

variable (M T)

/-- A positive ε works for every horizon. -/
theorem weight_boundary :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ε ≤ 1 ∧
      ∀ (K : ℕ) (w : stdSimplex ℝ H) (z : AllocationPrices H J),
        Cut M T K (incoming ε hε w).val z →
        ∀ h, w.val h = 0 → signedBudget M T z h ≤ 0 := by
  letI := households_nonempty M T
  let f h := utilityWeight M T h T.root * resourceCap M ^ (-M.gamma h)
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  let P := f i / (Fintype.card H : ℝ)
  have hc : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have hfi : 0 < f i := mul_pos (utilityWeight_pos M T i _)
    (Real.rpow_pos_of_pos (resourceCap_pos M) _)
  have hp : 0 < P := div_pos hfi hc
  have hm := marginalCap_pos M
  let ε := min 1 (P / marginalCap M / 2)
  have hε : 0 < ε := lt_min zero_lt_one (half_pos (div_pos hp hm))
  have hsmall : marginalCap M * ε < P := by
    have hle : ε < P / marginalCap M :=
      (min_le_right _ _).trans_lt (half_lt_self (div_pos hp hm))
    rw [mul_comm]
    exact (lt_div_iff₀ hm).mp hle
  refine ⟨ε, hε, min_le_left _ _, ?_⟩
  intro k w z hz h hw
  have hp0 : P ≤ z.price T.root := by
    apply (div_le_iff₀ hc).mpr
    calc
      f i = ∑ j, f i * w.val j := by rw [← Finset.mul_sum, w.property.2, mul_one]
      _ ≤ ∑ _j : H, z.price T.root := by
        apply Finset.sum_le_sum
        intro j hj
        have h1 : f i ≤ z.price T.root / (ε + w.val j) := by
          rw [div_eq_mul_inv]
          exact (hmin j hj).trans (hz.price_lower j T.root (by simp [T.depth_root]))
        exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hε.le) hfi.le).trans
          ((le_div_iff₀ (add_pos_of_pos_of_nonneg hε (w.property.1 j))).mp h1)
      _ = z.price T.root * (Fintype.card H : ℝ) := by
        simp [mul_comm]
  apply (hz.budget_le_wealth h).trans
  apply le_of_eq
  by_contra hn
  have hcomp := hz.complementarity h T.root
  rw [incomingQ, if_pos rfl] at hcomp
  have hfree := sub_eq_zero.mp ((mul_eq_zero.mp hcomp).resolve_right hn)
  have hb := hz.root_stationary_bound h hfree
  simp only [incoming, hw, add_zero, ← div_eq_mul_inv] at hb
  exact (not_lt_of_ge ((div_le_iff₀ hε).mp hb)) (hsmall.trans_le hp0)

/-- Fixed incoming multiplier version of the truncation problem. -/
theorem fixed_cut_of_brouwer (k : ℕ) (hfp : PriceBrouwer (Node M T k) H)
    (μ : H → ℝ) (hμ : ∀ h, 0 < μ h) : ∃ z, Cut M T k μ z := by
  obtain ⟨p, c, hc⟩ := finite_clearing_of_brouwer (economy M T μ hμ k) hfp
  exact ⟨_, pad_cut M T k hμ p c hc⟩

/-- Ordinary budget version. Both endpoint bounds on μ are independent of
the cutoff. This result has no hypothesis of a clearing-price selection. -/
theorem balanced_cuts_of_brouwer (hfp : ∀ k, PriceBrouwer (Node M T k) H) :
    ∃ U : ℝ, 0 < U ∧ ∀ k : ℕ, ∃ (μ : H → ℝ) (z : AllocationPrices H J),
      Cut M T k μ z ∧ (∀ h, 1/2 ≤ μ h ∧ μ h ≤ U) ∧ (∀ h, signedBudget M T z h = 0) := by
  obtain ⟨ε, hε, hε', hface⟩ := weight_boundary M T
  refine ⟨ε⁻¹, inv_pos.mpr hε, ?_⟩
  intro k
  let E := economy M T (fun _ => 1) (fun _ => zero_lt_one) k
  let ω := fun (h : H) (n : Node M T k) => M.endowment h (T.shock n.val)
  obtain ⟨w, p, hc, hb⟩ := finite_price_and_weight E (hfp k) (incoming ε hε)
    (incoming_continuous ε hε) (1/2) ε⁻¹ (by norm_num) (inv_pos.mpr hε)
    (fun w h => (incoming_bounds ε hε hε' w h).1)
    (fun w h => (incoming_bounds ε hε hε' w h).2) ω
  let μ := incoming ε hε w
  let c := demand (withMu E μ) p
  let z := pad M T k p.val c
  have hz : Cut M T k μ.val z := pad_cut M T k μ.property p.val c hc
  have hid (h : H) : signedBudget M T z h = budgetResidual ω c p.val h :=
    pad_sum M T k p.val c (fun n x => x - M.endowment h (T.shock n)) h
  refine ⟨μ.val, z, hz, incoming_bounds ε hε hε' w, ?_⟩
  have hbudget := hb (fun _ => rfl) (fun h hw => (hid h).ge.trans (hface k w z hz h hw))
  exact fun h => (hid h).trans (hbudget h)

end MarkovEquilibrium.FiniteLimit
