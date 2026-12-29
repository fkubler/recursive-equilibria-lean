import MarkovEquilibrium.FixedPoint.brouwer
import MarkovEquilibrium.DemandBrouwer

namespace MarkovEquilibrium.FinitePrimitives
open Model

theorem priceBrouwer (N H : Type*) [Fintype N] [Fintype H] : PriceBrouwer N H :=
  fun K hn hc hv f hf => brouwer_fixed_point K hv hc hn ⟨f, hf⟩

/-- Lemma 2. No clearing, demand, or fixed point assumption. -/
theorem finite_clearing_exists {H N : Type*} [Fintype H] [Fintype N] (M : FiniteEconomy H N) :
    ∃ p c, IsFiniteClearing M p c :=
  finite_clearing_of_brouwer M (priceBrouwer N H)

end MarkovEquilibrium.FinitePrimitives
