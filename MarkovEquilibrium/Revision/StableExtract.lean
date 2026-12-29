import MarkovEquilibrium.Revision.StableEdge
noncomputable section
namespace MarkovEquilibrium.Revision.Stable
open Model Classical Set Filter Topology PaperCE CanonicalTree TreeProbability
open PrimitiveBounds UniformTightness ContinuationAccounting TwoPV Continuation
set_option maxHeartbeats 1400000
variable {H S J : Type*} [Fintype H] [Fintype S]
variable {M : Economy H S} {T : EventTree M J} {s : S}

variable [Nonempty H] [Countable J] {z : AllocationPrices H J}
local notation "s₀" => T.shock T.root

local notation "X" => (encode M T z)

lemma graph_of_normalized (he : Equilibrium M T z) (hm : Markov M T z)
    (hr : z.price T.root = 1) : Graph M (T.shock T.root) X := by
  have hu := (equilibrium_iff M T).mp he
  have hz := Restriction.ce_innerConfiguration M T hu
  have hon := on_tree T z T.root
  rw [addr_root] at hon
  refine ⟨hon.1.trans hr,cap hz hr,?_,fun l i => (money hz l i).1,
    fun l i => (money hz l i).2,?_,?_,?_,?_,fun l t => (edge hz l t).1,
    fun l t => (edge hz l t).2.1,fun l t => (edge hz l t).2.2,test hz hm⟩
  · intro l i
    refine ⟨inner_consumption_uniform_lower hz i (follow T l),?_⟩
    have h := Finset.single_le_sum (fun j _ => (hz.consumption_pos j (follow T l)).le)
      (Finset.mem_univ i)
    rw [hz.clearing] at h
    exact h.trans (resources_le_cap M _)
  · intro l
    by_cases hl : 0 < mass M (T.shock T.root) l
    · rw [← follow_info T hl,(addr_info T _).1]
      simp_rw [(on_tree T z _).2.1,hz.clearing]
    rw [(off_tree T z hl).1,zero_mul,zero_mul]
  · intro i
    rw [hon.2.2.1,hon.2.2.2]
    have h : (∑' n, z.price n * (z.consumption i n - M.endowment i (T.shock n))) = 0 := by
      simp only [mul_sub]
      rw [((hu.2.2.2 i).1.2.1).tsum_sub ((hu.2.2.2 i).1.2.2.1),
        Compatibility.ce_budget_binding M T hu i,sub_self]
    simp_rw [Economy.endowment,← sub_sub,mul_sub _ (_ - _)] at h
    rw [(netFlow_summable M T hz i).tsum_sub (paid hz i)] at h
    simp only [infiniteWealth,payouts,subtreeFlow,root_ancestor,if_true]
    exact sub_eq_zero.mp h


  · intro l i
    by_cases hl : 0 < mass M (T.shock T.root) l
    · rw [← follow_info T hl,(addr_info T _).1,(on_tree T z _).1,
        (on_tree T z _).2.1,(on_tree T z _).2.2.1,wealth_split M T hz,
        ← sum_addr T (follow T l) (fun m => W X m i) (fun t ht => (missing T z _ _ ht i).1)]
      simp_rw [(on_tree T z _).2.2.1]
    have h := off_tree T z hl
    simp only [h.1,h.2.1,fun t => (off_tree T z (h.2.2.2.2 t)).2.1,Finset.sum_const_zero,
      zero_mul,zero_add]
  · intro l i
    by_cases hl : 0 < mass M (T.shock T.root) l
    · rw [← follow_info T hl,(addr_info T _).1,(on_tree T z _).1,(on_tree T z _).2.2.2,
        ← sum_addr T (follow T l) (fun m => D X m i) (fun t ht => (missing T z _ _ ht i).2)]
      simp_rw [(on_tree T z _).2.2.2]
      exact subtreeFlow_split M T (paid hz i) _
    have h := off_tree T z hl
    simp only [h.1,h.2.2.1,fun t => (off_tree T z (h.2.2.2.2 t)).2.2.1,Finset.sum_const_zero,
      zero_mul,zero_add]

theorem extract (hz : Equilibrium M T z) (hm : Markov M T z) :
    ∃ x, Graph M (T.shock T.root) x := by
  obtain ⟨y,hy,hr,hc,hw⟩ := normalize hz one_pos
  obtain ⟨f,hf⟩ := hm
  refine ⟨_,graph_of_normalized hy ⟨f,?_⟩ hr⟩
  intro n i
  rw [reducedState,hw,hc]
  exact hf n i

end MarkovEquilibrium.Revision.Stable
