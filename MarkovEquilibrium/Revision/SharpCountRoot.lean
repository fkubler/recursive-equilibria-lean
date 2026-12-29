import MarkovEquilibrium.Revision.SharpCountData

/-! Appendix C.3. A strictly positive division keeps the root weight
distinct from any weight reached by a nontrivial adjustment. -/
noncomputable section
namespace MarkovEquilibrium.Revision.SharpCount
open Classical Model Compatibility Continuation PrimitiveBounds Regularity
  TreeProbability Restriction TreeIsomorphism Impatient

variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
  {M : Economy H S} {T : EventTree M J} {z : AllocationPrices H J}

lemma root_positive (hz : CompetitiveEquilibrium M T z) (h : H)
    (hp : 0 < M.pledgeable h (T.shock T.root)) :
    0 < infiniteWealth M T h z.price (z.consumption h) T.root := by
  unfold infiniteWealth
  simp only [root_ancestor M T, if_true, mul_sub]
  rw [Summable.tsum_sub (hz.2.2.2 h).1.2.1 (ce_floor_summable M T hz h), ce_budget_binding M T hz h]
  apply sub_pos.mpr
  exact (ce_floor_summable M T hz h).tsum_lt_tsum
    (fun n => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (M.pledgeable_nonneg h _)) (hz.1 n).le)
    (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hp) (hz.1 T.root)) (hz.2.2.2 h).1.2.2.1

/-- Compare the continuation from a history with the original equilibrium.
Setting the incoming multipliers to the current ones is valid at either root. -/
lemma root_ne [Nonempty H] (hz : CompetitiveEquilibrium M T z) (hg : ∀ i, M.gamma i ≤ 2)
    (v : J) (hs : T.shock T.root = T.shock v) (h : H)
    (hp : 0 < M.pledgeable h (T.shock T.root))
    (hw : infiniteWealth M T h z.price (z.consumption h) v = 0) :
    nodeWeights M T z T.root ≠ nodeWeights M T z v := by
  intro he
  let F := fun n => ∑ i, (nodeQ M T z n i)⁻¹
  have hf (n : J) : 0 < F n := Finset.sum_pos
    (fun i _ => inv_pos.mpr (ce_nodeQ_pos_from_primitives M T hz i n)) Finset.univ_nonempty
  let κ := F v / F T.root
  have hk : 0 < κ := div_pos (hf _) (hf _)
  let U := descendantTree M T v
  let y := restrictedAllocation M T v κ z
  have hq (i : H) : nodeQ M U y U.root i = nodeQ M T z T.root i := by
    have h' : (nodeQ M T z T.root i)⁻¹ / F T.root = (nodeQ M T z v i)⁻¹ / F v := congrFun he i
    rw [← one_div, ← one_div, div_div, div_div, one_div, one_div, inv_inj] at h'
    rw [restricted_nodeQ M T hz.1 v hk]
    change F v / F T.root * nodeQ M T z v i = _
    rw [div_mul_eq_mul_div, div_eq_iff (hf T.root).ne', mul_comm (F v), h']
  have hu : InnerConfiguration M U (nodeQ M T z T.root) y := by
    have hx := ce_subtree_innerConfiguration M T hz v hk
    refine ⟨(ce_innerConfiguration M T hz).mu_pos, hx.price_pos, hx.consumption_pos, hx.clearing,
      hx.finite_present_value, hx.wealth_nonneg, ?_, ?_⟩
    · intro i j
      by_cases hj : j = U.root
      · subst j
        rw [incomingQ, if_pos rfl, hq]
      · have h' := hx.multiplier_drop i j
        rw [incomingQ, if_neg hj] at h' ⊢
        exact h'
    · intro i j
      by_cases hj : j = U.root
      · subst j
        rw [incomingQ, if_pos rfl, hq, sub_self, zero_mul]
      · have h' := hx.complementarity i j
        rw [incomingQ, if_neg hj] at h' ⊢
        exact h'
  let E : EventTreeIso M T U := eventTreeIso M T U hs
  have ha := PaperPolicy.unique M T hg (ce_innerConfiguration M T hz)
    (pullback_innerConfiguration M T U E hu)
  have hpos := root_positive hz h hp
  rw [ha, pullback_wealth M T U E, E.root, restricted_wealth M T v κ z] at hpos
  change 0 < infiniteWealth M T h z.price (z.consumption h) v / _ at hpos
  rw [hw, zero_div] at hpos
  exact lt_irrefl _ hpos

end MarkovEquilibrium.Revision.SharpCount
