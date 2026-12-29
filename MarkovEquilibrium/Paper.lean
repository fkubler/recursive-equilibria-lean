import MarkovEquilibrium.PaperFixedPoint
import MarkovEquilibrium.DemandLimit
import MarkovEquilibrium.PaperPolicy
import MarkovEquilibrium.Sufficiency

/-! Theorem 1. The equilibrium definition on the left of equilibrium_iff
does not assume that aggregate resources have finite present value. -/
noncomputable section
namespace MarkovEquilibrium.Paper
open Model Continuation MarkovPolicy FinitePrimitives PaperCE
variable {H S J K : Type*} [Fintype H] [Fintype S] [Countable J] [Countable K]
variable (M : Economy H S) (T : EventTree M J)

theorem inner_exists : InnerExists M T :=
  FiniteLimit.inner_exists_of_brouwer M T (fun _ => priceBrouwer _ _)

theorem theorem1a : ∃ z, Equilibrium M T z := by
  obtain ⟨μ, z, hz, hb⟩ :=
    FiniteLimit.budget_inner_exists_of_brouwer M T (fun _ => priceBrouwer _ _)
  exact ⟨z, equilibrium_of_zero_net hz hb⟩

theorem theorem1b {z : AllocationPrices H J} (hz : Equilibrium M T z) :
    Summable (fun n => z.price n * M.resources (T.shock n)) :=
  automatic_present_value M T hz

variable [Nonempty H]

theorem inner_exists_unique (hg : ∀ h, M.gamma h ≤ 2) (μ : H → ℝ)
    (hμ : ∀ h, 0 < μ h) : ∃! z, InnerConfiguration M T μ z := by
  obtain ⟨z, hz⟩ := inner_exists M T μ hμ
  exact ⟨z,hz,fun _ hy => PaperPolicy.unique M T hg hy hz⟩

variable [TopologicalSpace S] [DiscreteTopology S]
variable (R : S → EventTree M K) (hroot : ∀ s, (R s).shock (R s).root = s)
include hroot

/-- The same maps work on every event tree for the given economy. -/
theorem theorem1c (hg : ∀ h, M.gamma h ≤ 2) :
    ∃ P : Statements.StateSpace H S → Statements.ObservationSpace H,
      Continuous P ∧ (∀ x, Statements.ValidObservation (P x)) ∧
      ∀ (T : EventTree M J) z, Equilibrium M T z → Statements.Represents M T P z := by
  have hex := fun s => inner_exists M (R s)
  have hu : ∀ s, ∀ {μ : H → ℝ} {z z' : AllocationPrices H K},
      InnerConfiguration M (R s) μ z → InnerConfiguration M (R s) μ z' → z = z' :=
    fun s => PaperPolicy.unique M (R s) hg
  exact ⟨policy M R hex, continuous_policy_of_unique M R hex hu, policy_valid M R hex,
    fun T z hz => policy_represents_ce_of_unique M T R hroot hex hu
      ((equilibrium_iff M T).mp hz)⟩

theorem markov_equilibrium (hg : ∀ h, M.gamma h ≤ 2) :
    Statements.MarkovConclusion M T := by
  obtain ⟨z, hz⟩ := theorem1a M T
  exact MainTheorem.markov_equilibrium_from_primitives M T R hroot hg
    (fun s => PaperPolicy.finiteDemand M (R s)) (fun s => inner_exists M (R s))
    ⟨z, (equilibrium_iff M T).mp hz⟩

end MarkovEquilibrium.Paper
