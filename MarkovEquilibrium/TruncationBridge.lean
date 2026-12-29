import MarkovEquilibrium.FiniteTruncation
import MarkovEquilibrium.TruncationPrimitives
import MarkovEquilibrium.PrimitiveBounds

/-! # Applying the finite comparison principle to actual inner configurations -/

noncomputable section
open scoped BigOperators
open Classical

namespace MarkovEquilibrium.TruncationBridge
open Model Continuation FinitePrimitives FiniteTruncation TruncationPrimitives PrimitiveBounds

variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable (M : Economy H S) (T : EventTree M J)

theorem children_equal (K : ℕ) (n : Node M T K) :
    TruncationPrimitives.children (tree M T K) n = FiniteTruncation.children M T K n := by
  ext m
  simp only [TruncationPrimitives.children, FiniteTruncation.children,
    Finset.mem_filter, Finset.mem_univ]

theorem finite_incoming_sub_q (μ : H → ℝ) (hμ : ∀ h, 0 < μ h) (K : ℕ)
    (ν : H → Node M T K → ℝ) (h : H) (n : Node M T K) :
    incoming (tree M T K) (μ h) (effectiveQ (economy M T μ hμ K) ν h) n -
      effectiveQ (economy M T μ hμ K) ν h n = ν h n := by
  unfold incoming
  split_ifs with hn
  · subst n
    change μ h - effectiveQ (economy M T μ hμ K) ν h
      (economy M T μ hμ K).tree.root = _
    rw [effectiveQ_root]
    change μ h - (μ h - ν h (tree M T K).root) = _
    ring
  · change effectiveQ (economy M T μ hμ K) ν h
      ((economy M T μ hμ K).tree.parent n) - effectiveQ (economy M T μ hμ K) ν h n = _
    rw [effectiveQ_edge (economy M T μ hμ K) ν h n hn]
    ring

theorem finiteKKT_to_local (μ : H → ℝ) (hμ : ∀ h, 0 < μ h) (K : ℕ)
    (p : Node M T K → ℝ) (c ν : H → Node M T K → ℝ)
    (hc : FiniteKKT (economy M T μ hμ K) p c ν) (h : H) :
    LocalKKT (tree M T K) (μ h) (M.gamma h)
      (fun n => utilityWeight M T h n.val) (fun n => M.floor h (T.shock n.val))
      p (c h) (effectiveQ (economy M T μ hμ K) ν h)
      (finiteWealth (economy M T μ hμ K) h p (c h)) (fun _ => 0) := by
  refine ⟨hc.2.1 h, hc.2.2.2.2.1 h, (hc.2.2.1 h).2, fun _ => le_rfl,
    hc.2.2.2.2.2.1 h, ?_, ?_, ?_⟩
  · intro n
    have he := finite_incoming_sub_q M T μ hμ K ν h n
    have hn := hc.2.2.2.1 h n
    linarith
  · intro n
    rw [finite_incoming_sub_q]
    exact hc.2.2.2.2.2.2 h n
  · intro n
    rw [children_equal]
    simpa only [add_zero] using finiteWealth_accounting M T μ hμ K h p (c h) n

theorem incoming_restrict (μ : H → ℝ) (z : AllocationPrices H J) (K : ℕ)
    (h : H) (n : Node M T K) :
    incoming (tree M T K) (μ h) (fun n => nodeQ M T z n.val h) n =
      incomingQ M T μ z h n.val := by
  have he : n = (tree M T K).root ↔ n.val = T.root := Subtype.ext_iff
  unfold incoming incomingQ
  simp only [he]
  rfl

theorem inner_to_local {μ : H → ℝ} {z : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) (K : ℕ) (h : H) :
    LocalKKT (tree M T K) (μ h) (M.gamma h)
      (fun n => utilityWeight M T h n.val) (fun n => M.floor h (T.shock n.val))
      (fun n => z.price n.val) (fun n => z.consumption h n.val)
      (fun n => nodeQ M T z n.val h)
      (fun n => infiniteWealth M T h z.price (z.consumption h) n.val)
      (omittedChildrenFlow M T K (infiniteWealth M T h z.price (z.consumption h))) := by
  refine ⟨fun n => hz.consumption_pos h n.val, fun n => inner_nodeQ_pos hz h n.val,
    fun n => hz.wealth_nonneg h n.val, restricted_terminal_inflow_nonneg M T hz K h,
    ?_, ?_, ?_, ?_⟩
  · intro n
    unfold nodeQ
    field_simp [(hz.price_pos n.val).ne']
  · intro n
    rw [incoming_restrict]
    exact hz.multiplier_drop h n.val
  · intro n
    rw [incoming_restrict]
    exact hz.complementarity h n.val
  · intro n
    rw [children_equal]
    exact restricted_wealth_accounting M T hz K h n

/-- Actual finite auxiliary demand dominates the infinite configuration at
the same prices, and its monetary error is bounded by the actual PV tail. -/
theorem finite_approximation {μ : H → ℝ} {z : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) (K : ℕ)
    (c ν : H → Node M T K → ℝ)
    (hc : FiniteKKT (economy M T μ hz.mu_pos K) (fun n => z.price n.val) c ν) :
    (∀ h n, z.consumption h n.val ≤ c h n) ∧
    (∀ h, (∑ n : Node M T K, z.price n.val * (c h n - z.consumption h n.val)) ≤
      ∑' n : {n // n ∉ truncationSet M T K}, z.price n.val * M.resources (T.shock n.val)) := by
  have hl := fun h => inner_to_local M T hz K h
  have hf := fun h => finiteKKT_to_local M T μ hz.mu_pos K _ c ν hc h
  constructor
  · intro h
    exact truncation_consumption_ge (tree M T K) (μ h) (M.gamma h) _ _ _ _ _ _ _ _ _ _
      (M.gamma_pos h) (fun n => utilityWeight_pos M T h n.val)
      (fun n => hz.price_pos n.val) (hl h) (hf h)
  · intro h
    apply expenditure_error_le_tail M T hz K h (c h)
    exact truncation_root_wealth_le (tree M T K) (μ h) (M.gamma h) _ _ _ _ _ _ _ _ _ _
      (M.gamma_pos h) (fun n => utilityWeight_pos M T h n.val)
      (fun n => hz.price_pos n.val) (hl h) (hf h)

theorem finite_consumption_bound {μ : H → ℝ} {z : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) (K : ℕ)
    (c ν : H → Node M T K → ℝ)
    (hc : FiniteKKT (economy M T μ hz.mu_pos K) (fun n => z.price n.val) c ν) :
    ∀ h n, c h n ≤ (resourceCap M) ^ 2 / uniformConsumptionFloor M h := by
  intro h
  apply truncation_consumption_bound (tree M T K) (μ h) (M.gamma h) _ _ _ _ _ _ _ _ _ _
    (M.gamma_pos h) (fun n => utilityWeight_pos M T h n.val)
    (fun n => hz.price_pos n.val) (inner_to_local M T hz K h)
    (finiteKKT_to_local M T μ hz.mu_pos K _ c ν hc h)
    (uniformConsumptionFloor M h) (resourceCap M) (uniformConsumptionFloor_pos M h)
  · intro n
    exact inner_consumption_uniform_lower hz h n.val
  · intro n
    exact (hz.consumption_le_resources h n.val).trans (resources_le_cap M _)
  · intro n
    exact (floor_le_resources M h (T.shock n.val)).trans (resources_le_cap M _)

end MarkovEquilibrium.TruncationBridge
