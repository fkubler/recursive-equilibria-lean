import MarkovEquilibrium.SingleFormula

/-!
# Lemma 4 in price coordinates

Exponentiation gives a bijection between zeros in log coordinates and
positive price vectors clearing the inner market. The index at p is the
sign of the excess-supply determinant evaluated at log p.
-/

noncomputable section
namespace MarkovEquilibrium.FinitePrimitives
open Model
variable {N : Type*}

private theorem log_expPrice (y : N → ℝ) : Real.log ∘ (expPrice y).val = y :=
  funext fun i => Real.log_exp (y i)

private theorem expPrice_log (p : N → ℝ) (hp : PositivePrice p) :
    (expPrice (Real.log ∘ p)).val = p := funext fun i => Real.exp_log (hp i)

variable {H : Type*} [Fintype H] [Fintype N]

/-- A sum over all clearing price vectors, with no repetitions. -/
theorem lemma4_prices (M : FiniteEconomy H N)
    (hr : ∀ p c, IsFiniteClearing M p c →
      SingleFormula M (Real.log ∘ p) ∧ jacDet (logResidual M) (Real.log ∘ p) ≠ 0) :
    ∃ s : Finset (N → ℝ), (∀ p, p ∈ s ↔ ∃ c, IsFiniteClearing M p c) ∧
      (∑ p ∈ s, if 0 < jacDet (logResidual M) (Real.log ∘ p) then (1 : ℤ) else -1) = 1 := by
  classical
  have hf : RegularFormulas M := by
    intro y hy
    obtain ⟨c, hc⟩ := (logResidual_zero_iff M y).mp hy
    simpa only [log_expPrice] using hr _ c hc
  obtain ⟨s, hs, hi⟩ := lemma4_regular M hf
  let f : (N → ℝ) ↪ (N → ℝ) :=
    ⟨fun y => (expPrice y).val, Function.LeftInverse.injective
      (g := fun p => Real.log ∘ p) log_expPrice⟩
  refine ⟨s.map f, fun p => ?_, ?_⟩
  · rw [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (logResidual_zero_iff M y).mp ((hs y).mp hy)
    · rintro ⟨c, hc⟩
      have he := expPrice_log p hc.1
      refine ⟨Real.log ∘ p, (hs _).mpr ((logResidual_zero_iff M _).mpr ?_), he⟩
      rw [he]
      exact ⟨c, hc⟩
  · rw [Finset.sum_map]
    exact Eq.trans (Finset.sum_congr rfl fun y _ => by
      rw [show Real.log ∘ f y = y from log_expPrice y]) hi

/-- The unique regular solution conclusion, stated directly for a price. -/
theorem lemma4_unique_price (M : FiniteEconomy H N)
    (p : N → ℝ) (c : H → N → ℝ) (hp : IsFiniteClearing M p c)
    (hu : ∀ q d, IsFiniteClearing M q d → q = p)
    (hf : SingleFormula M (Real.log ∘ p))
    (hn : jacDet (logResidual M) (Real.log ∘ p) ≠ 0) :
    0 < jacDet (logResidual M) (Real.log ∘ p) := by
  apply finite_unique_det_pos M _ _ _ ((smooth_from_formula M hf).differentiableAt le_rfl) hn
  · rw [logResidual_zero_iff, expPrice_log p hp.1]
    exact ⟨c, hp⟩
  · intro y hy
    obtain ⟨d, hd⟩ := (logResidual_zero_iff M y).mp hy
    exact (log_expPrice y).symm.trans (congrArg (fun q => Real.log ∘ q) (hu _ d hd))

end MarkovEquilibrium.FinitePrimitives
