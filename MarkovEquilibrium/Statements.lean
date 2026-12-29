import MarkovEquilibrium.Model
import MarkovEquilibrium.Recursive
import MarkovEquilibrium.Finite

/-!
# Economic targets and the earlier abstract interface

Declarations ending in `Claim` are proposition definitions, not proofs or axioms.
This module preserves the original targets and the abstract `EconomicBridge`
interface. The new public result is
`MainTheorem.markov_equilibrium_from_primitives`: it proves uniqueness,
closedness, continuity, and CE restriction, assuming only the stated finite
and infinite auxiliary existences and competitive existence. It does not
assume or use an `EconomicBridge`. See `FiniteOptimality`, `InfiniteUniqueness`,
`UniformTightness`, `Restriction`, and `TreeIsomorphism` for the concrete proofs.
The proof of the original index target is in `FiniteDegree.lean`.
-/

noncomputable section
open scoped BigOperators

namespace MarkovEquilibrium
namespace Statements
open Model

variable {H N : Type*} [Fintype H] [Nonempty H] [Fintype N]

def DemandSelection (M : FiniteEconomy H N)
    (D : (N → ℝ) → H → N → ℝ) : Prop :=
  ∀ p, PositivePrice p → ∀ h, IsAuxiliaryDemand M h p (D p h)

/-- The block-formula conclusion of finite Lemma 1. -/
def BlockRepresentation (M : FiniteEconomy H N) (h : H) (p c : N → ℝ) : Prop := by
  classical
  exact ∃ free : Finset N, ∃ bound : Finset (Finset N),
    (∀ n, (n ∈ free ∨ ∃ B ∈ bound, n ∈ B)) ∧
    (∀ B ∈ bound, Disjoint free B) ∧
    (∀ B ∈ bound, ∀ B' ∈ bound, B ≠ B' → Disjoint B B') ∧
    (∀ n ∈ free, c n = Real.rpow (M.a h n / (M.mu h * p n)) (1 / M.gamma h)) ∧
    ∀ B ∈ bound, B.Nonempty ∧ 0 < ∑ k ∈ B, p k * M.floor h k ∧
      ∀ n ∈ B, c n = cesDemandOnBlock M h p B n

/-- Formal target corresponding to finite Lemma 1; NOT a theorem proved here. -/
def FiniteDemandClaim (M : FiniteEconomy H N) : Prop :=
  ∃ D : (N → ℝ) → H → N → ℝ,
    DemandSelection M D ∧
    (∀ p, PositivePrice p → ∀ h c, IsAuxiliaryDemand M h p c → c = D p h) ∧
    (∀ p, PositivePrice p → ∀ h n, 0 < D p h n) ∧
    ContinuousOn D {p | PositivePrice p} ∧
    (∃ K : ℕ, ∃ A : Fin K → (N → ℝ) → H → N → ℝ,
      (∀ i, AnalyticOnNhd ℝ (A i) {p | PositivePrice p}) ∧
      ∀ p, PositivePrice p → ∃ i, D p = A i p) ∧
    ∀ p, PositivePrice p → ∀ h, BlockRepresentation M h p (D p h)

/-- Formal target corresponding to finite Lemma 2; NOT a theorem proved here. -/
def FiniteExistenceClaim (M : FiniteEconomy H N) : Prop :=
  ∃ p c, IsFiniteClearing M p c

def priceResidual (M : FiniteEconomy H N)
    (D : (N → ℝ) → H → N → ℝ) (x : N → ℝ) : N → ℝ :=
  fun n => x n * (M.resources n - ∑ h, D (fun k => (x k) ^ 2) h n)

/-- Full economic energy inequality of Lemma 3. The algebra and integration
substeps are proved in `Finite.lean`; the full primitive energy inequality is now proved in `FiniteEnergy.lean`;
this older proposition definition is retained for reference. -/
def FiniteEnergyClaim (M : FiniteEconomy H N) : Prop :=
  (∀ h, M.gamma h ≤ 2) →
  ∀ D, DemandSelection M D → ∀ x y, PositivePrice x → PositivePrice y →
    (∑ n, (M.resources n - ∑ h, M.floor h n) * (x n - y n) ^ 2) ≤
      ∑ n, (x n - y n) * (priceResidual M D x n - priceResidual M D y n)

def logResidual (M : FiniteEconomy H N)
    (D : (N → ℝ) → H → N → ℝ) (y : N → ℝ) : N → ℝ :=
  fun n => M.resources n - ∑ h, D (fun k => Real.exp (y k)) h n

def logJacobian (M : FiniteEconomy H N)
    (D : (N → ℝ) → H → N → ℝ) (y : N → ℝ) : Matrix N N ℝ := by
  classical
  exact fun i j => (fderiv ℝ (logResidual M D) y) (Pi.single j 1) i

/-- Negative-index consequence of finite Lemma 4. Proved for every demand
selection in `FinitePrimitives.finite_index_claim`. -/
def FiniteIndexClaim (M : FiniteEconomy H N) : Prop := by
  classical
  exact ∀ D, DemandSelection M D → ∀ y,
    logResidual M D y = 0 → DifferentiableAt ℝ (logResidual M D) y →
    Matrix.det (logJacobian M D y) < 0 →
    ∃ y', y' ≠ y ∧ logResidual M D y' = 0

omit [Nonempty H] in
/-- The uniqueness deduction for the actual finite economic definitions,
conditional on the named claim arguments. The new theorem
`FinitePrimitives.finite_clearing_unique` derives uniqueness from the primitives
and finite KKT existence, without these claim arguments. -/
theorem finite_price_unique_from_claims (M : FiniteEconomy H N)
    (hdemand : FiniteDemandClaim M) (henergy : FiniteEnergyClaim M)
    (hgamma : ∀ h, M.gamma h ≤ 2)
    {p q : N → ℝ} {c d : H → N → ℝ}
    (hp : IsFiniteClearing M p c) (hq : IsFiniteClearing M q d) : p = q := by
  obtain ⟨D, hsel, huniq, _, _, _, _⟩ := hdemand
  let C : (N → ℝ) → N → ℝ := fun price n => ∑ h, D price h n
  have hpc : ∀ h, D p h = c h :=
    fun h => (huniq p hp.1 h (c h) (hp.2.1 h)).symm
  have hqd : ∀ h, D q h = d h :=
    fun h => (huniq q hq.1 h (d h) (hq.2.1 h)).symm
  have hCp : C p = M.resources := by
    funext n
    simpa only [C, hpc] using hp.2.2 n
  have hCq : C q = M.resources := by
    funext n
    simpa only [C, hqd] using hq.2.2 n
  apply FiniteMarket.clearing_price_unique_of_energy M.resources
    (fun n => M.resources n - ∑ h, M.floor h n) C M.slack_pos
    ?_ hp.1 hq.1 hCp hCq
  intro x hx y hy
  exact henergy hgamma D hsel x y hx hy

omit [Nonempty H] in
/-- Finite Lemmas 1--3 imply unique price/allocation clearing. This theorem
does not discharge the three analytic claims appearing in its hypotheses. -/
theorem finite_unique_clearing_from_claims (M : FiniteEconomy H N)
    (hdemand : FiniteDemandClaim M) (hexists : FiniteExistenceClaim M)
    (henergy : FiniteEnergyClaim M) (hgamma : ∀ h, M.gamma h ≤ 2) :
    ∃! z : (N → ℝ) × (H → N → ℝ), IsFiniteClearing M z.1 z.2 := by
  obtain ⟨p, c, hpc⟩ := hexists
  refine ⟨(p, c), hpc, ?_⟩
  intro z hz
  have hprice := finite_price_unique_from_claims M hdemand henergy hgamma hz hpc
  obtain ⟨D, _, huniq, _, _, _, _⟩ := hdemand
  apply Prod.ext hprice
  funext h
  calc
    z.2 h = D z.1 h := huniq z.1 hz.1 h (z.2 h) (hz.2.1 h)
    _ = D p h := congrArg (fun r => D r h) hprice
    _ = c h := (huniq p hpc.1 h (c h) (hpc.2.1 h)).symm

section Infinite

variable {S J : Type*} [Fintype S] [Countable J]
variable [TopologicalSpace S] [DiscreteTopology S]

abbrev StateSpace (H S : Type*) [Fintype H] :=
  S × {w : H → ℝ // w ∈ (WeightDomain : Set (H → ℝ))}

abbrev ObservationSpace (H : Type*) := (H → ℝ) × (H → ℝ)

def ValidObservation (o : ObservationSpace H) : Prop :=
  (∀ h, 0 < o.1 h) ∧ o.2 ∈ (WeightDomain : Set (H → ℝ))

def Represents (M : Economy H S) (T : EventTree M J)
    (policy : StateSpace H S → ObservationSpace H) (z : AllocationPrices H J) : Prop :=
  ∀ n, ∃ hw : nodeWeights M T z (T.parent n) ∈ (WeightDomain : Set (H → ℝ)),
    observation M T z n = policy (T.shock n, ⟨nodeWeights M T z (T.parent n), hw⟩)

/-- Exact policy conclusion: common continuous consumption and updated-weight
maps on shock times the interior simplex, representing every equilibrium. -/
def MarkovConclusion (M : Economy H S) (T : EventTree M J) : Prop :=
  ∃ policy : StateSpace H S → ObservationSpace H,
    Continuous policy ∧ (∀ s, ValidObservation (policy s)) ∧
    (∀ z, CompetitiveEquilibrium M T z → Represents M T policy z) ∧
    ∃ z, CompetitiveEquilibrium M T z ∧ Represents M T policy z

/-- The primitive economic theorem requested in the note.
This is a proposition DEFINITION, not an asserted theorem. -/
def MarkovExistenceClaim (M : Economy H S) (T : EventTree M J)
    [DiscreteTopology S] : Prop :=
  (∀ h, M.gamma h ≤ 2) →
  (∃ z, CompetitiveEquilibrium M T z) → MarkovConclusion M T

/-- The earlier abstract economic/analytic bridge. Its fields are assumptions, with
no global instance or inhabitant supplied by this project. They correspond
to infinite continuation existence/uniqueness, compactness/closedness, and
restriction of a competitive equilibrium to an inner continuation problem.

`K` is a compact ambient continuation space. The price/consumption bounds
and closed-graph arguments are assumptions of this older interface.
The new main theorem derives them concretely and bypasses this structure.
-/
structure EconomicBridge (M : Economy H S) (T : EventTree M J)
    (K : Type*) [TopologicalSpace K] where
  relation : StateSpace H S → K → Prop
  wellPosed : Recursive.WellPosed relation
  closedGraph : IsClosed {p : StateSpace H S × K | relation p.1 p.2}
  observe : K → ObservationSpace H
  observe_continuous : Continuous observe
  observe_valid : ∀ s k, relation s k → ValidObservation (observe k)
  weights_valid : ∀ z, CompetitiveEquilibrium M T z → ∀ n,
    nodeWeights M T z n ∈ (WeightDomain : Set (H → ℝ))
  restriction : ∀ z (hz : CompetitiveEquilibrium M T z) n,
    Recursive.RealizedBy relation observe
      (T.shock n, ⟨nodeWeights M T z (T.parent n), weights_valid z hz (T.parent n)⟩)
      (observation M T z n)

omit [Nonempty H] [Countable J] [DiscreteTopology S] in
/-- Fully proved conditional reduction for the concrete economic definitions.
It is NOT a proof of `MarkovExistenceClaim`: an `EconomicBridge` is still
required, and this project does not derive one from gamma ≤ 2. -/
theorem conditional_economic_markov_existence
    (M : Economy H S) (T : EventTree M J)
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (B : EconomicBridge M T K)
    (hexists : ∃ z, CompetitiveEquilibrium M T z) : MarkovConclusion M T := by
  let policy := Recursive.observedPolicy B.wellPosed B.observe
  have hcont : Continuous policy :=
    Recursive.continuous_observedPolicy B.wellPosed B.closedGraph B.observe B.observe_continuous
  have hvalid : ∀ s, ValidObservation (policy s) := by
    intro s
    exact B.observe_valid s _ (Recursive.selected_spec B.wellPosed s)
  have hrep : ∀ z, CompetitiveEquilibrium M T z → Represents M T policy z := by
    intro z hz n
    refine ⟨B.weights_valid z hz (T.parent n), ?_⟩
    exact (Recursive.observedPolicy_of_realized B.wellPosed B.observe
      (B.restriction z hz n)).symm
  refine ⟨policy, hcont, hvalid, hrep, ?_⟩
  obtain ⟨z, hz⟩ := hexists
  exact ⟨z, hz, hrep z hz⟩

end Infinite
end Statements
end MarkovEquilibrium
