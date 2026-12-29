import MarkovEquilibrium.TreeIsomorphism
import MarkovEquilibrium.UniformTightness
import MarkovEquilibrium.Statements

/-!
# Continuous policies from concrete continuation equilibria

The topological argument uses the compact graph on positive multiplier
boxes proved from primitives in `UniformTightness`. The private assembly
lemmas expose uniqueness only so that the economic uniqueness theorem can
be applied once, in the final primitive theorem.
-/

noncomputable section
open scoped BigOperators Topology
open Filter Set

namespace MarkovEquilibrium.MarkovPolicy
open Model Continuation UniformTightness PrimitiveBounds TreeIsomorphism

variable {H S J K : Type*} [Fintype H] [Nonempty H] [Fintype S]
variable [Countable J] [Countable K]
variable (M : Economy H S) (T : EventTree M J)

abbrev PositiveMultiplier := {μ : H → ℝ // ∀ h, 0 < μ h}

def InnerExists : Prop := ∀ μ : H → ℝ, (∀ h, 0 < μ h) → ∃ z, InnerConfiguration M T μ z

def selectedInner (hex : InnerExists M T) (μ : PositiveMultiplier (H := H)) : AllocationPrices H J :=
  Classical.choose (hex μ.val μ.property)

theorem selectedInner_spec (hex : InnerExists M T) (μ : PositiveMultiplier (H := H)) :
    InnerConfiguration M T μ.val (selectedInner M T hex μ) :=
  Classical.choose_spec (hex μ.val μ.property)

def selectedCoordinates (hex : InnerExists M T) (μ : PositiveMultiplier (H := H)) : Coordinates H J :=
  (μ.val, (selectedInner M T hex μ).price, (selectedInner M T hex μ).consumption)

/-- Compact graph and uniqueness imply continuity. The compactness
hypothesis is discharged here by the primitive PV and consumption bounds. -/
theorem continuous_selectedCoordinates_of_unique (hex : InnerExists M T)
    (huniq : ∀ {μ : H → ℝ} {z z' : AllocationPrices H J},
      InnerConfiguration M T μ z → InnerConfiguration M T μ z' → z = z') :
    Continuous (selectedCoordinates M T hex) := by
  apply continuous_iff_continuousAt.mpr
  intro μ₀
  obtain ⟨hmin, _, hminle⟩ := Finset.exists_min_image Finset.univ μ₀.val Finset.univ_nonempty
  obtain ⟨hmax, _, hlemax⟩ := Finset.exists_max_image Finset.univ μ₀.val Finset.univ_nonempty
  let m : ℝ := μ₀.val hmin / 2
  let U : ℝ := μ₀.val hmax + 1
  have hm : 0 < m := div_pos (μ₀.property hmin) (by norm_num)
  have hU : 0 < U := by dsimp [U]; linarith [μ₀.property hmax]
  have hlo : ∀ h, m < μ₀.val h := by
    intro h
    have hminh := hminle h (Finset.mem_univ h)
    dsimp [m]
    linarith [μ₀.property hmin]
  have hup : ∀ h, μ₀.val h < U := by
    intro h
    have hmaxh := hlemax h (Finset.mem_univ h)
    dsimp [U]
    linarith
  have hbox : ∀ᶠ μ : PositiveMultiplier (H := H) in 𝓝 μ₀,
      ∀ h, m ≤ μ.val h ∧ μ.val h ≤ U := by
    apply eventually_all.mpr
    intro h
    have hc : Continuous (fun μ : PositiveMultiplier (H := H) => μ.val h) :=
      (continuous_apply h).comp continuous_subtype_val
    filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds (hlo h) (hup h))] with μ hμ
    exact ⟨hμ.1.le, hμ.2.le⟩
  apply (isCompact_innerGraphOnBox M T hm hU).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [hbox] with μ hμ
    exact ⟨selectedInner_spec M T hex μ, hμ⟩
  · intro x hx hcluster
    have hfstcluster : MapClusterPt x.1 (𝓝 μ₀) (fun μ : PositiveMultiplier (H := H) => μ.val) :=
      hcluster.continuousAt_comp continuous_fst.continuousAt
    have hμeq : x.1 = μ₀.val :=
      eq_of_nhds_neBot (hfstcluster.clusterPt.mono continuous_subtype_val.continuousAt)
    have hxeq : x.allocation = selectedInner M T hex μ₀ :=
      huniq (hμeq ▸ hx.1) (selectedInner_spec M T hex μ₀)
    apply Prod.ext hμeq
    exact Prod.ext (congrArg AllocationPrices.price hxeq) (congrArg AllocationPrices.consumption hxeq)

theorem continuous_selected_price_of_unique (hex : InnerExists M T)
    (huniq : ∀ {μ : H → ℝ} {z z' : AllocationPrices H J},
      InnerConfiguration M T μ z → InnerConfiguration M T μ z' → z = z') :
    Continuous (fun μ => (selectedInner M T hex μ).price) :=
  continuous_fst.comp (continuous_snd.comp (continuous_selectedCoordinates_of_unique M T hex huniq))

theorem continuous_selected_consumption_of_unique (hex : InnerExists M T)
    (huniq : ∀ {μ : H → ℝ} {z z' : AllocationPrices H J},
      InnerConfiguration M T μ z → InnerConfiguration M T μ z' → z = z') :
    Continuous (fun μ => (selectedInner M T hex μ).consumption) :=
  continuous_snd.comp (continuous_snd.comp (continuous_selectedCoordinates_of_unique M T hex huniq))

/-- Current consumption and normalized outgoing multipliers are continuous
functions of the selected concrete continuation, by their CRRA formulas. -/
theorem continuous_selected_observation_of_unique (hex : InnerExists M T)
    (huniq : ∀ {μ : H → ℝ} {z z' : AllocationPrices H J},
      InnerConfiguration M T μ z → InnerConfiguration M T μ z' → z = z') (n : J) :
    Continuous (fun μ => observation M T (selectedInner M T hex μ) n) := by
  have hp : Continuous (fun μ => (selectedInner M T hex μ).price n) :=
    (continuous_apply n).comp (continuous_selected_price_of_unique M T hex huniq)
  have hc : ∀ h, Continuous (fun μ => (selectedInner M T hex μ).consumption h n) :=
    fun h => (continuous_apply n).comp ((continuous_apply h).comp
      (continuous_selected_consumption_of_unique M T hex huniq))
  have hq : ∀ h, Continuous (fun μ => nodeQ M T (selectedInner M T hex μ) n h) := by
    intro h
    exact (continuous_const.mul ((hc h).rpow_const
      (fun μ => Or.inl ((selectedInner_spec M T hex μ).consumption_pos h n).ne'))).div hp
      (fun μ => ((selectedInner_spec M T hex μ).price_pos n).ne')
  have hqi : ∀ h, Continuous (fun μ => (nodeQ M T (selectedInner M T hex μ) n h)⁻¹) :=
    fun h => (hq h).inv₀ (fun μ => (inner_nodeQ_pos (selectedInner_spec M T hex μ) h n).ne')
  have hsum : Continuous (fun μ => ∑ h, (nodeQ M T (selectedInner M T hex μ) n h)⁻¹) :=
    continuous_finset_sum _ (fun h _ => hqi h)
  apply Continuous.prodMk
  · exact continuous_pi hc
  · apply continuous_pi
    intro h
    apply (hqi h).div hsum
    intro μ
    exact (Finset.sum_pos (fun j _ => inv_pos.mpr (inner_nodeQ_pos (selectedInner_spec M T hex μ) j n))
      Finset.univ_nonempty).ne'

abbrev IncomingWeights := {w : H → ℝ // w ∈ (WeightDomain : Set (H → ℝ))}

def weightsToMultiplier (w : IncomingWeights (H := H)) : PositiveMultiplier (H := H) :=
  ⟨fun h => (w.val h)⁻¹, fun h => inv_pos.mpr (w.property.1 h)⟩

theorem continuous_weightsToMultiplier : Continuous (weightsToMultiplier (H := H)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro h
  exact ((continuous_apply h).comp continuous_subtype_val).inv₀ (fun w => (w.property.1 h).ne')

section Policies
variable [TopologicalSpace S] [DiscreteTopology S]
variable (R : S → EventTree M K) (hroot : ∀ s, (R s).shock (R s).root = s)

def policy (hex : ∀ s, InnerExists M (R s)) : Statements.StateSpace H S → Statements.ObservationSpace H :=
  fun x => observation M (R x.1) (selectedInner M (R x.1) (hex x.1) (weightsToMultiplier x.2)) (R x.1).root

theorem continuous_policy_of_unique (hex : ∀ s, InnerExists M (R s))
    (huniq : ∀ s, ∀ {μ : H → ℝ} {z z' : AllocationPrices H K},
      InnerConfiguration M (R s) μ z → InnerConfiguration M (R s) μ z' → z = z') :
    Continuous (policy M R hex) := by
  apply continuous_prod_of_discrete_left.mpr
  intro s
  exact (continuous_selected_observation_of_unique M (R s) (hex s) (huniq s) (R s).root).comp
    continuous_weightsToMultiplier

theorem policy_valid (hex : ∀ s, InnerExists M (R s)) (x : Statements.StateSpace H S) :
    Statements.ValidObservation (policy M R hex x) := by
  have hz := selectedInner_spec M (R x.1) (hex x.1) (weightsToMultiplier x.2)
  exact ⟨fun h => hz.consumption_pos h (R x.1).root,
    normalizedInverse_mem _ (fun h => inner_nodeQ_pos hz h (R x.1).root)⟩

include hroot
theorem policy_represents_ce_of_unique (hex : ∀ s, InnerExists M (R s))
    (huniq : ∀ s, ∀ {μ : H → ℝ} {z z' : AllocationPrices H K},
      InnerConfiguration M (R s) μ z → InnerConfiguration M (R s) μ z' → z = z')
    {z : AllocationPrices H J} (hz : CompetitiveEquilibrium M T z) :
    Statements.Represents M T (policy M R hex) z := by
  intro n
  let w : IncomingWeights (H := H) :=
    ⟨nodeWeights M T z (T.parent n), Regularity.ce_nodeWeights_valid_from_primitives M T hz (T.parent n)⟩
  have hl := ce_normalizedRestrictionTo_inner M T (R (T.shock n)) hz n (hroot (T.shock n))
  have hs := selectedInner_spec M (R (T.shock n)) (hex (T.shock n)) (weightsToMultiplier w)
  have he := huniq (T.shock n) hl hs
  refine ⟨w.property, ?_⟩
  have ho := ce_normalizedRestrictionTo_observation M T (R (T.shock n)) hz n (hroot (T.shock n))
  rw [he] at ho
  exact ho.symm

/-- Assembly lemma; the final primitive theorem instantiates `huniq` with
the proved infinite economic uniqueness theorem. Closedness and compatibility
are already entirely discharged in this statement. -/
theorem markovConclusion_of_inner_unique (hex : ∀ s, InnerExists M (R s))
    (huniq : ∀ s, ∀ {μ : H → ℝ} {z z' : AllocationPrices H K},
      InnerConfiguration M (R s) μ z → InnerConfiguration M (R s) μ z' → z = z')
    (hce : ∃ z, CompetitiveEquilibrium M T z) : Statements.MarkovConclusion M T := by
  refine ⟨policy M R hex, continuous_policy_of_unique M R hex huniq,
    policy_valid M R hex, ?_, ?_⟩
  · intro z hz
    exact policy_represents_ce_of_unique M T R hroot hex huniq hz
  · obtain ⟨z, hz⟩ := hce
    exact ⟨z, hz, policy_represents_ce_of_unique M T R hroot hex huniq hz⟩

end Policies
end MarkovEquilibrium.MarkovPolicy
