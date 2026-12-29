import MarkovEquilibrium.MarkovPolicy
import MarkovEquilibrium.InfiniteUniqueness

/-!
# The primitive Markov-equilibrium theorem

For arbitrary finitely many households with heterogeneous `0 < γ_h ≤ 2`,
uniqueness, closedness, continuity and the restriction of competitive
equilibria are conclusions of the imported proofs. The only additional
economic hypotheses below are explicitly named existence hypotheses.

`R s` is a reference representation of the Markov event tree starting in
shock `s`; its numbering of histories is immaterial by `TreeIsomorphism`.
-/

noncomputable section
open scoped BigOperators

namespace MarkovEquilibrium.MainTheorem
open Model Continuation MarkovPolicy

variable {H S J K : Type*} [Fintype H] [Nonempty H] [Fintype S]
variable [Countable J] [Countable K]
variable (M : Economy H S) (T : EventTree M J)

/-- Existence of finite auxiliary KKT demands, at every positive price,
for the actual depth truncations. This is an existence hypothesis only. -/
def FiniteInnerExists : Prop :=
  ∀ (μ : H → ℝ) (hμ : ∀ h, 0 < μ h) (cutoff : ℕ),
    FinitePrimitives.FiniteKKTExistence (FiniteTruncation.economy M T μ hμ cutoff)

/-- The full infinite inner allocation and its price are unique. There is
no uniqueness hypothesis: the only supplied economic result is existence
of finite demands. -/
theorem inner_unique_from_primitives (hfinite : FiniteInnerExists M T)
    (hgamma : ∀ h, M.gamma h ≤ 2)
    {μ : H → ℝ} {z z' : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) (hz' : InnerConfiguration M T μ z') : z = z' :=
  InfiniteUniqueness.innerConfiguration_eq hz hz' (hfinite μ hz.mu_pos) hgamma

section Markov
variable [TopologicalSpace S] [DiscreteTopology S]
variable (R : S → EventTree M K) (hroot : ∀ s, (R s).shock (R s).root = s)
include hroot

/-- Continuous consumption and outgoing-weight policies represent every
competitive equilibrium. Only finite and infinite auxiliary existence are
assumed; primitive uniqueness, compactness, closedness and CE restriction
are all proved in the dependency chain. -/
theorem continuous_markov_policy_from_primitives
    (hgamma : ∀ h, M.gamma h ≤ 2)
    (hfinite : ∀ s, FiniteInnerExists M (R s))
    (hinner : ∀ s, InnerExists M (R s)) :
    ∃ P : Statements.StateSpace H S → Statements.ObservationSpace H,
      Continuous P ∧ (∀ x, Statements.ValidObservation (P x)) ∧
      ∀ z, CompetitiveEquilibrium M T z → Statements.Represents M T P z := by
  have huniq : ∀ s, ∀ {μ : H → ℝ} {z z' : AllocationPrices H K},
      InnerConfiguration M (R s) μ z → InnerConfiguration M (R s) μ z' → z = z' := by
    intro s μ z z' hz hz'
    exact inner_unique_from_primitives M (R s) (hfinite s) hgamma hz hz'
  exact ⟨policy M R hinner, continuous_policy_of_unique M R hinner huniq,
    policy_valid M R hinner,
    fun z hz => policy_represents_ce_of_unique M T R hroot hinner huniq hz⟩

/-- The requested existence theorem: competitive-equilibrium existence
and auxiliary-demand existence suffice for a continuous Markov policy in
the current shock and the preceding normalized Negishi weights.

Neither uniqueness, closedness, continuity, nor compatibility is a premise.
The conclusion is the concrete `Model.CompetitiveEquilibrium` conclusion
recorded in `Statements.MarkovConclusion`. -/
theorem markov_equilibrium_from_primitives
    (hgamma : ∀ h, M.gamma h ≤ 2)
    (hfinite : ∀ s, FiniteInnerExists M (R s))
    (hinner : ∀ s, InnerExists M (R s))
    (hce : ∃ z, CompetitiveEquilibrium M T z) : Statements.MarkovConclusion M T := by
  have huniq : ∀ s, ∀ {μ : H → ℝ} {z z' : AllocationPrices H K},
      InnerConfiguration M (R s) μ z → InnerConfiguration M (R s) μ z' → z = z' := by
    intro s μ z z' hz hz'
    exact inner_unique_from_primitives M (R s) (hfinite s) hgamma hz hz'
  exact markovConclusion_of_inner_unique M T R hroot hinner huniq hce

end Markov
end MarkovEquilibrium.MainTheorem
