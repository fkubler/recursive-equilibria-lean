import MarkovEquilibrium.Revision.StableEncode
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
variable {μ : H → ℝ} (hz : InnerConfiguration M T μ z)
include hz

lemma edge (l : List S) (t : S) :
    let A := fun i => U M (T.shock T.root) X (t::l) i * p X l
    let B := fun i => U M (T.shock T.root) X l i * p X (t::l)
    (∀ i, A i ≤ B i) ∧ (∀ i, A i = B i ∨ W X (t::l) i = 0) ∧ (∃ i, A i = B i) := by
  by_cases hl : 0 < mass M (T.shock T.root) (t::l)
  · let n := follow T (t::l)
    let v := follow T l
    have ha := follow_info T hl
    have hv := follow_info T (step_pos M _ _ _ hl).1
    have hs := (step_pos M _ _ _ hl).2
    have hh := (addr_info T v).1
    rw [show addr T v = l from hv] at hh
    rw [hh] at hs
    obtain ⟨hn,hpar⟩ := (T.child_iff v n).mp (follow_child hs).1
    have hq (i : H) : nodeQ M T z n i ≤ nodeQ M T z v i ∧
        (nodeQ M T z n i = nodeQ M T z v i ∨ W X (t::l) i = 0) := by
      have hd := hz.multiplier_drop i n
      have hc := hz.complementarity i n
      rw [incomingQ,if_neg hn,hpar] at hd hc
      rw [← ha,(on_tree T z _).2.2.1]
      exact ⟨hd,(mul_eq_zero.mp hc).imp_left (fun h => (sub_eq_zero.mp h).symm)⟩
    have hprice : 0 < p X (t::l) := by rw [← ha,(on_tree T z _).1]; exact hz.price_pos _
    have hvp : 0 < p X l := by rw [← hv,(on_tree T z _).1]; exact hz.price_pos _
    simp only [q_eq,show addr T n = t::l from ha,show addr T v = l from hv,
      div_le_div_iff₀ hprice hvp,div_eq_div_iff hprice.ne' hvp.ne'] at hq
    have hpos := (mul_pos (slackFloor_pos M) (hz.price_pos n)).trans_le
      (dividendValue_lower M T hz (slackFloor_le M) n)
    rw [← sum_wealth_eq_dividendValue M T hz] at hpos
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    exact ⟨fun i => (hq i).1,fun i => (hq i).2,
      i,(hq i).2.resolve_right (by rw [← ha,(on_tree T z _).2.2.1]; exact hi)⟩
  have h := off_tree T z hl
  simp only [h.1,h.2.2.2.1,zero_mul,mul_zero,le_refl,forall_const,true_or,
    exists_const,and_self]


lemma test (hm : Markov M T z) : Test X := by
  obtain ⟨f,hf⟩ := hm
  have step (a t : S) (h : 0 < p X [t,a]) (w : ∀ i, 0 < W X [a] i) (i : H) :
      f (t,nodeWeights M T z T.root) i = c X [t,a] i := by
    have hl : 0 < mass M (T.shock T.root) [t,a] := by
      by_contra hn
      exact h.ne' (off_tree T z hn).1
    obtain ⟨ha,ht⟩ := step_pos M _ _ _ hl
    have h₁ := follow_info T ha
    have h₂ := follow_info T hl
    have hs := (addr_info T (follow T [a])).1
    rw [h₁] at hs
    rw [hs] at ht
    obtain ⟨he,hshock⟩ := follow_child ht
    have hpar := ((T.child_iff _ _).mp he).2
    have hp : 0 < M.transition (T.shock (follow T [])) a := (step_pos M _ _ _ ha).2
    obtain ⟨hne,hh⟩ := (T.child_iff _ _).mp (follow_child hp).1
    have hq : nodeQ M T z (follow T [a]) = nodeQ M T z T.root := by
      funext j
      have hw := w j
      rw [← h₁,(on_tree T z _).2.2.1] at hw
      have hc := hz.complementarity j (follow T [a])
      rw [incomingQ,if_neg hne,hh] at hc
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hw.ne')).symm
    have hh' := hf (follow T [t,a]) i
    rw [reducedState,hshock,hpar,nodeWeights,hq] at hh'
    exact hh'
  intro a b t h₁ h₂ w₁ w₂ i
  exact (step a t h₁ w₁ i).symm.trans (step b t h₂ w₂ i)

end MarkovEquilibrium.Revision.Stable
