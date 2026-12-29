import Mathlib.Topology.Compactness.Compact

/-!
# The logical step from unique continuations to Markov policies

This file formalizes the final, abstract step of Theorem 1 in
`markov_equilibrium.tex`.  The state type is intended to be the product of
the current shock and the incoming normalized Negishi weights.

The hypotheses `WellPosed R` and `hlocal` below are explicit proof
obligations.  This file does **not** prove them for the CRRA economy, and
it must not be described as a proof of the primitive economic existence
theorem.  No extra axiom or `sorry` is used.

The continuity theorem gives a genuine sufficient topological condition:
a closed continuation relation with a compact continuation space.
Deriving the requisite compact sets and closedness from the economic
tail estimates is a separate obligation.
-/

set_option autoImplicit false

universe u v w uE uN

namespace MarkovEquilibrium
namespace Recursive

variable {State : Type u} {Continuation : Type v} {Observation : Type w}

/-- Existence and uniqueness of the entire continuation, at every state. -/
structure WellPosed (R : State → Continuation → Prop) : Prop where
  exists_continuation : ∀ s, ∃ k, R s k
  unique_continuation : ∀ {s k₁ k₂}, R s k₁ → R s k₂ → k₁ = k₂

/-- The unique continuation selected at a state. -/
noncomputable def selected {R : State → Continuation → Prop}
    (h : WellPosed R) (s : State) : Continuation :=
  Classical.choose (h.exists_continuation s)

theorem selected_spec {R : State → Continuation → Prop}
    (h : WellPosed R) (s : State) : R s (selected h s) :=
  Classical.choose_spec (h.exists_continuation s)

theorem eq_selected {R : State → Continuation → Prop}
    (h : WellPosed R) {s : State} {k : Continuation} (hk : R s k) :
    k = selected h s :=
  h.unique_continuation hk (selected_spec h s)

theorem mem_iff_eq_selected {R : State → Continuation → Prop}
    (h : WellPosed R) {s : State} {k : Continuation} :
    R s k ↔ k = selected h s := by
  constructor
  · exact eq_selected h
  · intro hk
    subst k
    exact selected_spec h s

theorem selected_unique {R : State → Continuation → Prop}
    (h : WellPosed R) (f : State → Continuation) (hf : ∀ s, R s (f s)) :
    f = selected h := by
  funext s
  exact eq_selected h (hf s)

/-- Any observation of the continuation, such as current consumption and
updated weights, becomes a policy on the proposed state space. -/
noncomputable def observedPolicy {R : State → Continuation → Prop}
    (h : WellPosed R) (observe : Continuation → Observation) :
    State → Observation :=
  fun s => observe (selected h s)

theorem observedPolicy_eq {R : State → Continuation → Prop}
    (h : WellPosed R) (observe : Continuation → Observation)
    {s : State} {k : Continuation} (hk : R s k) :
    observedPolicy h observe s = observe k := by
  exact congrArg observe (eq_selected h hk).symm

/-- `z` is the current observation of some valid continuation at `s`. -/
def RealizedBy (R : State → Continuation → Prop)
    (observe : Continuation → Observation) (s : State) (z : Observation) : Prop :=
  ∃ k, R s k ∧ observe k = z

theorem observedPolicy_of_realized {R : State → Continuation → Prop}
    (h : WellPosed R) (observe : Continuation → Observation)
    {s : State} {z : Observation} (hz : RealizedBy R observe s z) :
    observedPolicy h observe s = z := by
  obtain ⟨k, hk, hkz⟩ := hz
  exact (observedPolicy_eq h observe hk).trans hkz

variable {Equilibrium : Type uE} {Node : Type uN}

/-- A fixed equilibrium path is represented by the same policy at every node. -/
def IsMarkovFor (state : Equilibrium → Node → State)
    (observation : Equilibrium → Node → Observation)
    (policy : State → Observation) (e : Equilibrium) : Prop :=
  ∀ n, observation e n = policy (state e n)

/-- The universal Markov conclusion, conditional on well-posed continuation
problems and the restriction of each equilibrium to those problems. -/
theorem every_equilibrium_markov
    {R : State → Continuation → Prop} (h : WellPosed R)
    (observe : Continuation → Observation)
    (isEquilibrium : Equilibrium → Prop)
    (state : Equilibrium → Node → State)
    (observation : Equilibrium → Node → Observation)
    (hlocal : ∀ e, isEquilibrium e → ∀ n,
      RealizedBy R observe (state e n) (observation e n)) :
    ∀ e, isEquilibrium e →
      IsMarkovFor state observation (observedPolicy h observe) e := by
  intro e he n
  exact (observedPolicy_of_realized h observe (hlocal e he n)).symm

/-- The existence conclusion inherits, and explicitly retains, the premise
that a competitive equilibrium exists. -/
theorem conditional_markov_existence
    {R : State → Continuation → Prop} (h : WellPosed R)
    (observe : Continuation → Observation)
    (isEquilibrium : Equilibrium → Prop)
    (state : Equilibrium → Node → State)
    (observation : Equilibrium → Node → Observation)
    (hlocal : ∀ e, isEquilibrium e → ∀ n,
      RealizedBy R observe (state e n) (observation e n))
    (hexists : ∃ e, isEquilibrium e) :
    ∃ policy : State → Observation,
      (∀ e, isEquilibrium e → IsMarkovFor state observation policy e) ∧
      ∃ e, isEquilibrium e ∧ IsMarkovFor state observation policy e := by
  refine ⟨observedPolicy h observe, ?_, ?_⟩
  · exact every_equilibrium_markov h observe isEquilibrium state observation hlocal
  · obtain ⟨e, he⟩ := hexists
    exact ⟨e, he,
      every_equilibrium_markov h observe isEquilibrium state observation hlocal e he⟩

section Topology

theorem selected_graph {R : State → Continuation → Prop} (h : WellPosed R) :
    {p : State × Continuation | selected h p.1 = p.2} =
      {p : State × Continuation | R p.1 p.2} := by
  ext p
  change selected h p.1 = p.2 ↔ R p.1 p.2
  constructor
  · intro hp
    rw [← hp]
    exact selected_spec h p.1
  · intro hp
    exact (eq_selected h hp).symm

variable [TopologicalSpace State] [TopologicalSpace Continuation]

/-- A closed graph and compact continuation space imply continuity of the
unique continuation.  Compactness is an explicit assumption, not inferred
here from economic primitives. -/
theorem continuous_selected_of_closed_graph
    [CompactSpace Continuation]
    {R : State → Continuation → Prop} (h : WellPosed R)
    (hclosed : IsClosed {p : State × Continuation | R p.1 p.2}) :
    Continuous (selected h) := by
  rw [continuous_iff_isClosed]
  intro s hs
  have hintersection :
      IsClosed ({p : State × Continuation | R p.1 p.2} ∩ Prod.snd ⁻¹' s) :=
    hclosed.inter (hs.preimage continuous_snd)
  have himage := isClosedMap_fst_of_compactSpace _ hintersection
  have heq : Prod.fst ''
      ({p : State × Continuation | R p.1 p.2} ∩ Prod.snd ⁻¹' s) =
      (selected h) ⁻¹' s := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨x', k⟩, ⟨hk, hks⟩, hxx⟩ := hx
      change x' = x at hxx
      subst x'
      change selected h x ∈ s
      change k ∈ s at hks
      have hkeq : k = selected h x := eq_selected h hk
      rw [← hkeq]
      exact hks
    · intro hx
      exact ⟨(x, selected h x), ⟨selected_spec h x, hx⟩, rfl⟩
  rw [heq] at himage
  exact himage

theorem continuous_observedPolicy
    [CompactSpace Continuation] [TopologicalSpace Observation]
    {R : State → Continuation → Prop} (h : WellPosed R)
    (hclosed : IsClosed {p : State × Continuation | R p.1 p.2})
    (observe : Continuation → Observation) (hobserve : Continuous observe) :
    Continuous (observedPolicy h observe) :=
  hobserve.comp (continuous_selected_of_closed_graph h hclosed)

/-- Continuous policies and an equilibrium represented by them, conditional
on the stated analytic and economic inputs. -/
theorem conditional_continuous_markov_existence
    [CompactSpace Continuation] [TopologicalSpace Observation]
    {R : State → Continuation → Prop} (h : WellPosed R)
    (hclosed : IsClosed {p : State × Continuation | R p.1 p.2})
    (observe : Continuation → Observation) (hobserve : Continuous observe)
    (isEquilibrium : Equilibrium → Prop)
    (state : Equilibrium → Node → State)
    (observation : Equilibrium → Node → Observation)
    (hlocal : ∀ e, isEquilibrium e → ∀ n,
      RealizedBy R observe (state e n) (observation e n))
    (hexists : ∃ e, isEquilibrium e) :
    ∃ policy : State → Observation, Continuous policy ∧
      (∀ e, isEquilibrium e → IsMarkovFor state observation policy e) ∧
      ∃ e, isEquilibrium e ∧ IsMarkovFor state observation policy e := by
  refine ⟨observedPolicy h observe,
    continuous_observedPolicy h hclosed observe hobserve, ?_, ?_⟩
  · exact every_equilibrium_markov h observe isEquilibrium state observation hlocal
  · obtain ⟨e, he⟩ := hexists
    exact ⟨e, he,
      every_equilibrium_markov h observe isEquilibrium state observation hlocal e he⟩

end Topology

section StateCollisions

variable {Index : Type uN}

/-- Two histories with the same proposed state and different observations
rule out a policy representation of that path.  This does not rule out a
different equilibrium path admitting a policy representation. -/
theorem no_policy_of_collision
    (state : Index → State) (observation : Index → Observation)
    {i j : Index} (hs : state i = state j)
    (hdifferent : observation i ≠ observation j) :
    ¬ ∃ policy : State → Observation,
      ∀ n, observation n = policy (state n) := by
  intro hpolicy
  obtain ⟨policy, hp⟩ := hpolicy
  apply hdifferent
  calc
    observation i = policy (state i) := hp i
    _ = policy (state j) := congrArg policy hs
    _ = observation j := (hp j).symm

/-- A path admits a policy on the proposed state space exactly when its
observations are constant on every state fiber. -/
theorem exists_policy_iff_fiber_constant [Nonempty Observation]
    (state : Index → State) (observation : Index → Observation) :
    (∃ policy : State → Observation, ∀ n, observation n = policy (state n)) ↔
    ∀ i j, state i = state j → observation i = observation j := by
  classical
  constructor
  · intro hp i j hs
    obtain ⟨policy, hp⟩ := hp
    calc
      observation i = policy (state i) := hp i
      _ = policy (state j) := congrArg policy hs
      _ = observation j := (hp j).symm
  · intro hfiber
    have hvalue : ∀ s : State, ∃ z : Observation,
        ∀ i, state i = s → observation i = z := by
      intro s
      by_cases hs : ∃ i, state i = s
      · obtain ⟨i, hi⟩ := hs
        refine ⟨observation i, ?_⟩
        intro j hj
        exact hfiber j i (hj.trans hi.symm)
      · refine ⟨Classical.choice (inferInstance : Nonempty Observation), ?_⟩
        intro i hi
        exact False.elim (hs ⟨i, hi⟩)
    refine ⟨fun s => Classical.choose (hvalue s), ?_⟩
    intro i
    exact Classical.choose_spec (hvalue (state i)) i rfl

end StateCollisions

end Recursive
end MarkovEquilibrium
