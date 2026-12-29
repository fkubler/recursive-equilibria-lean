import MarkovEquilibrium.SignedCE
import MarkovEquilibrium.Restriction

/-! Price normalization, including infinite net constraints. -/
open Filter
noncomputable section
namespace MarkovEquilibrium.PaperCE
open Model
variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable {M : Economy H S} {T : EventTree M J} {z : AllocationPrices H J}

theorem NetLE.mul {d : J → ℝ} (hd : NetLE d) {k : ℝ} (hk : 0 < k) :
    NetLE (fun i => k * d i) := by
  intro ε he
  filter_upwards [hd _ (div_pos he hk)] with I hI
  rw [← Finset.mul_sum,mul_comm]
  exact (le_div_iff₀ hk).mp hI

theorem SignedFeasible.rescale {h : H} {p c : J → ℝ} (hc : SignedFeasible M T h p c)
    {k : ℝ} (hk : 0 < k) : SignedFeasible M T h (fun i => k * p i) c := by
  refine ⟨hc.nonneg,hc.utility_sum,?_,fun v hv => ?_⟩
  · simpa only [mul_assoc] using hc.budget.mul hk
  · simpa only [mul_neg,mul_ite,mul_zero,mul_assoc] using (hc.floors v hv).mul hk

theorem normalize (hz : Equilibrium M T z) {κ : ℝ} (hk : 0 < κ) :
    ∃ w, Equilibrium M T w ∧ w.price T.root = κ ∧ w.consumption = z.consumption ∧
      (∀ n, nodeWeights M T w n = nodeWeights M T z n) := by
  let a := κ / z.price T.root
  have ha := div_pos hk (hz.positive T.root)
  let w : AllocationPrices H J := ⟨fun n => a * z.price n,z.consumption⟩
  refine ⟨w,⟨fun n => mul_pos ha (hz.positive n),hz.consumption_pos,hz.clears,
    fun h => (hz.feasible h).rescale ha,?_⟩,
    div_mul_cancel₀ _ (hz.positive T.root).ne', rfl,fun n => ?_⟩
  · intro h c hc
    apply hz.optimal
    have ht := hc.rescale (inv_pos.mpr ha)
    simpa only [w,a,inv_mul_cancel_left₀ ha.ne'] using ht
  · have hq : nodeQ M T w n = fun i => a⁻¹ * nodeQ M T z n i := by
      funext i
      simp only [nodeQ,w,div_eq_mul_inv,mul_inv_rev]
      ring
    unfold nodeWeights
    rw [hq]
    exact Restriction.normalizedInverse_scale _ (inv_ne_zero ha.ne')
end MarkovEquilibrium.PaperCE
