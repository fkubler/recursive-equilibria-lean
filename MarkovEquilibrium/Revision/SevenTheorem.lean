import MarkovEquilibrium.Revision.SevenEncode
import MarkovEquilibrium.Revision.SevenChain
import MarkovEquilibrium.Revision.SevenSystem
import MarkovEquilibrium.Revision.SevenImpossible
import MarkovEquilibrium.Revision.SevenGeometry

/-! Theorem 3, with a common rational witness in all three parts. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven
open Model OneDirection PaperCE Shock

theorem theorem3a {J : Type*} [Countable J] {M : Economy Bool Shock} (h : Matches M)
    (T : EventTree M J) (z : AllocationPrices Bool J) (hz : Equilibrium M T z) :
    ¬ Consistent M T z := by
  intro hm
  obtain ⟨p⟩ := h.policy ((equilibrium_iff M T).mp hz) hm
  obtain ⟨_,_,hg⟩ := Game.geometry p.system.z (by norm_num; exact p.system.bz)
  exact p.system.impossible hg

theorem theorem3 :
    Fintype.card Shock = 7 ∧ Matches base.E ∧ (∀ s t n, 6 ≤ n → Walk s t n) ∧
    (∀ {J : Type} [Countable J] {M : Economy Bool Shock}, Matches M →
      ∀ (T : EventTree M J) z, Equilibrium M T z → ¬ Consistent M T z) ∧
    (Equilibrium base.E base.T base.plan ∧ (Support base.E base.T base.plan).Finite ∧
      (Support base.E base.T base.plan).ncard = 6 ∧ ¬ base.Markov base.plan) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : ℝ, v ≠ v₀ → |v - v₀| < ε →
      ∃ r : Run, r.v = v ∧ r.Markov r.plan ∧ (Support r.E r.T r.plan).Finite :=
  ⟨seven_shocks,base_matches,primitive,fun h => theorem3a h,theorem3b,theorem3c⟩

end MarkovEquilibrium.Revision.Seven
