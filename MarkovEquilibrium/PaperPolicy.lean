import MarkovEquilibrium.MainTheorem
import MarkovEquilibrium.DemandExistence

/-! Theorem 1(c), without any existence premise. Work on the closed domain
of incoming multipliers admitting a continuation. Extend continuous log
observations by Tietze and normalize the weight coordinates. The extension
is a representation and is only used to evaluate actual CE histories. -/
noncomputable section
open scoped BigOperators Topology
open Filter Set

namespace MarkovEquilibrium.PaperPolicy
open Model Continuation UniformTightness PrimitiveBounds TreeIsomorphism MarkovPolicy
variable {H S J K : Type*} [Fintype H] [Nonempty H] [Fintype S]
variable [Countable J] [Countable K]
variable (M : Economy H S) (T : EventTree M J)

theorem finiteDemand : MainTheorem.FiniteInnerExists M T :=
  fun _ _ _ => FinitePrimitives.finiteKKT_exists _

theorem unique (hg : ∀ h, M.gamma h ≤ 2)
    {μ : H → ℝ} {z z' : AllocationPrices H J}
    (hz : InnerConfiguration M T μ z) (hz' : InnerConfiguration M T μ z') : z = z' :=
  MainTheorem.inner_unique_from_primitives M T (finiteDemand M T) hg hz hz'

def domain : Set (PositiveMultiplier (H := H)) :=
  {μ | ∃ z, InnerConfiguration M T μ.val z}

theorem local_box (μ₀ : PositiveMultiplier (H := H)) :
    ∃ m U : ℝ, 0 < m ∧ 0 < U ∧ ∀ᶠ μ : PositiveMultiplier (H := H) in 𝓝 μ₀,
      ∀ h, m ≤ μ.val h ∧ μ.val h ≤ U := by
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
  refine ⟨m, U, hm, hU, ?_⟩
  have hbox : ∀ᶠ μ : PositiveMultiplier (H := H) in 𝓝 μ₀,
      ∀ h, m ≤ μ.val h ∧ μ.val h ≤ U := by
    apply eventually_all.mpr
    intro h
    have hc : Continuous (fun μ : PositiveMultiplier (H := H) => μ.val h) :=
      (continuous_apply h).comp continuous_subtype_val
    filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds (hlo h) (hup h))] with μ hμ
    exact ⟨hμ.1.le, hμ.2.le⟩
  exact hbox

theorem closed_domain : IsClosed (domain M T) := by
  apply isClosed_iff_frequently.mpr
  intro μ hμ
  obtain ⟨m, U, hm, hU, hb⟩ := local_box μ
  have hc := ((isCompact_innerGraphOnBox M T hm hU).image continuous_fst).isClosed
  have hv : μ.val ∈ Prod.fst '' innerGraphOnBox M T m U := by
    apply hc.mem_of_frequently_of_tendsto _ continuous_subtype_val.continuousAt
    apply (hμ.and_eventually hb).mono
    rintro x ⟨⟨z,hz⟩,hx⟩
    exact ⟨(x.val, z.price, z.consumption), ⟨hz,hx⟩,rfl⟩
  obtain ⟨x, ⟨hz,_⟩, hx⟩ := hv
  change ∃ z, InnerConfiguration M T μ.val z
  rw [show μ.val = x.1 from hx.symm]
  exact ⟨Coordinates.allocation x, hz⟩

def chosen (μ : ↥(domain M T)) : AllocationPrices H J := Classical.choose μ.property

theorem chosen_spec (μ : ↥(domain M T)) :
    InnerConfiguration M T μ.val.val (chosen M T μ) :=
  Classical.choose_spec μ.property

def coords (μ : ↥(domain M T)) : Coordinates H J :=
  (μ.val.val, (chosen M T μ).price, (chosen M T μ).consumption)

theorem continuous_coords_of_unique
    (huniq : ∀ {μ : H → ℝ} {z z' : AllocationPrices H J},
      InnerConfiguration M T μ z → InnerConfiguration M T μ z' → z = z') :
    Continuous (coords M T) := by
  apply continuous_iff_continuousAt.mpr
  intro μ₀
  obtain ⟨m, U, hm, hU, hbox⟩ := local_box μ₀.val
  apply (isCompact_innerGraphOnBox M T hm hU).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [continuous_subtype_val.continuousAt.eventually hbox] with μ hμ
    exact ⟨chosen_spec M T μ, hμ⟩
  · intro x hx hcluster
    have hfstcluster : MapClusterPt x.1 (𝓝 μ₀) (fun μ : ↥(domain M T) => μ.val.val) :=
      hcluster.continuousAt_comp continuous_fst.continuousAt
    have hμeq : x.1 = μ₀.val.val :=
      eq_of_nhds_neBot (hfstcluster.clusterPt.mono (continuous_subtype_val.comp continuous_subtype_val).continuousAt)
    have hxeq : x.allocation = chosen M T μ₀ :=
      huniq (hμeq ▸ hx.1) (chosen_spec M T μ₀)
    apply Prod.ext hμeq
    exact Prod.ext (congrArg AllocationPrices.price hxeq) (congrArg AllocationPrices.consumption hxeq)

theorem continuous_chosen_price_of_unique 
    (huniq : ∀ {μ : H → ℝ} {z z' : AllocationPrices H J},
      InnerConfiguration M T μ z → InnerConfiguration M T μ z' → z = z') :
    Continuous (fun μ => (chosen M T μ).price) :=
  continuous_fst.comp (continuous_snd.comp (continuous_coords_of_unique M T huniq))

theorem continuous_chosen_consumption_of_unique 
    (huniq : ∀ {μ : H → ℝ} {z z' : AllocationPrices H J},
      InnerConfiguration M T μ z → InnerConfiguration M T μ z' → z = z') :
    Continuous (fun μ => (chosen M T μ).consumption) :=
  continuous_snd.comp (continuous_snd.comp (continuous_coords_of_unique M T huniq))

/-- Current consumption and normalized outgoing multipliers are continuous
functions of the selected concrete continuation, by their CRRA formulas. -/
theorem continuous_chosen_observation_of_unique 
    (huniq : ∀ {μ : H → ℝ} {z z' : AllocationPrices H J},
      InnerConfiguration M T μ z → InnerConfiguration M T μ z' → z = z') (n : J) :
    Continuous (fun μ => observation M T (chosen M T μ) n) := by
  have hp : Continuous (fun μ => (chosen M T μ).price n) :=
    (continuous_apply n).comp (continuous_chosen_price_of_unique M T huniq)
  have hc : ∀ h, Continuous (fun μ => (chosen M T μ).consumption h n) :=
    fun h => (continuous_apply n).comp ((continuous_apply h).comp
      (continuous_chosen_consumption_of_unique M T huniq))
  have hq : ∀ h, Continuous (fun μ => nodeQ M T (chosen M T μ) n h) := by
    intro h
    exact (continuous_const.mul ((hc h).rpow_const
      (fun μ => Or.inl ((chosen_spec M T μ).consumption_pos h n).ne'))).div hp
      (fun μ => ((chosen_spec M T μ).price_pos n).ne')
  have hqi : ∀ h, Continuous (fun μ => (nodeQ M T (chosen M T μ) n h)⁻¹) :=
    fun h => (hq h).inv₀ (fun μ => (inner_nodeQ_pos (chosen_spec M T μ) h n).ne')
  have hsum : Continuous (fun μ => ∑ h, (nodeQ M T (chosen M T μ) n h)⁻¹) :=
    continuous_finset_sum _ (fun h _ => hqi h)
  apply Continuous.prodMk
  · exact continuous_pi hc
  · apply continuous_pi
    intro h
    apply (hqi h).div hsum
    intro μ
    exact (Finset.sum_pos (fun j _ => inv_pos.mpr (inner_nodeQ_pos (chosen_spec M T μ) j n))
      Finset.univ_nonempty).ne'


/-- Positivity-preserving extension of a vector of continuous observations. -/
theorem extend_pos {X : Type*} [TopologicalSpace X] [NormalSpace X] {d : Set X}
    (hd : IsClosed d) (f : d → H → ℝ) (hf : Continuous f) (hp : ∀ x h, 0 < f x h) :
    ∃ g : X → H → ℝ, Continuous g ∧ (∀ x h, 0 < g x h) ∧ ∀ x : d, g x = f x := by
  let L : C(d,H → ℝ) := ⟨fun x h => Real.log (f x h),
    continuous_pi (fun h => ((continuous_apply h).comp hf).log (fun x => (hp x h).ne'))⟩
  obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq hd L
  refine ⟨fun x h => Real.exp (G x h), continuous_pi (fun h =>
    ((continuous_apply h).comp G.continuous).rexp), fun _ _ => Real.exp_pos _, ?_⟩
  intro x
  funext h
  have h1 : G x.val h = Real.log (f x h) := congrFun (DFunLike.congr_fun hG x) h
  exact (congrArg Real.exp h1).trans (Real.exp_log (hp x h))

theorem extend_root (hg : ∀ h, M.gamma h ≤ 2) :
    ∃ P : PositiveMultiplier (H := H) → Statements.ObservationSpace H,
      Continuous P ∧ (∀ x, Statements.ValidObservation (P x)) ∧
      ∀ (μ : PositiveMultiplier (H := H)) z, InnerConfiguration M T μ.val z →
        P μ = observation M T z T.root := by
  let f := fun x : ↥(domain M T) => observation M T (chosen M T x) T.root
  have hf : Continuous f := continuous_chosen_observation_of_unique M T (unique M T hg) T.root
  have hv : ∀ x, Statements.ValidObservation (f x) := fun x =>
    ⟨fun h => (chosen_spec M T x).consumption_pos h T.root,
     normalizedInverse_mem _ (fun h => inner_nodeQ_pos (chosen_spec M T x) h T.root)⟩
  obtain ⟨c, hc, cp, ce⟩ := extend_pos (closed_domain M T) (fun x => (f x).1) hf.fst
    (fun x => (hv x).1)
  obtain ⟨w, hw, wp, we⟩ := extend_pos (closed_domain M T) (fun x => (f x).2) hf.snd
    (fun x => (hv x).2.1)
  have hp := fun x => Finset.sum_pos (s := Finset.univ) (fun h _ => wp x h) Finset.univ_nonempty
  refine ⟨fun x => (c x, fun h => w x h / ∑ i, w x i), hc.prodMk (continuous_pi (fun h =>
    ((continuous_apply h).comp hw).div (continuous_finset_sum _ (fun i _ =>
      (continuous_apply i).comp hw)) (fun x => (hp x).ne'))), ?_, ?_⟩
  · intro x
    exact ⟨cp x, fun h => div_pos (wp x h) (hp x), by
      dsimp; rw [← Finset.sum_div, div_self (hp x).ne']⟩
  · intro μ z hz
    let x : ↥(domain M T) := ⟨μ, z, hz⟩
    have he : chosen M T x = z := unique M T hg (chosen_spec M T x) hz
    have h1 : c μ = (f x).1 := ce x
    have h2 : w μ = (f x).2 := we x
    dsimp only
    rw [h1,h2, (hv x).2.2]
    simp only [div_one, Prod.mk.eta]
    unfold f
    rw [he]

variable [TopologicalSpace S] [DiscreteTopology S]
variable (R : S → EventTree M K) (hroot : ∀ s, (R s).shock (R s).root = s)
include hroot

/-- A single pair of continuous policies works across all CE and all histories.
There is no hypothesis that an inner market clears at any off-path state. -/
theorem continuous_representation (hg : ∀ h, M.gamma h ≤ 2) :
    ∃ P : Statements.StateSpace H S → Statements.ObservationSpace H,
      Continuous P ∧ (∀ x, Statements.ValidObservation (P x)) ∧
      ∀ z, CompetitiveEquilibrium M T z → Statements.Represents M T P z := by
  choose F hf hv he using fun s => extend_root M (R s) hg
  refine ⟨fun x => F x.1 (weightsToMultiplier x.2), ?_, fun x => hv _ _, ?_⟩
  · exact continuous_prod_of_discrete_left.mpr
      (fun s => (hf s).comp continuous_weightsToMultiplier)
  intro z hz n
  let w : IncomingWeights (H := H) :=
    ⟨nodeWeights M T z (T.parent n), Regularity.ce_nodeWeights_valid_from_primitives M T hz (T.parent n)⟩
  have hl := ce_normalizedRestrictionTo_inner M T (R (T.shock n)) hz n (hroot (T.shock n))
  have ho := ce_normalizedRestrictionTo_observation M T (R (T.shock n)) hz n (hroot (T.shock n))
  exact ⟨w.property, ho.symm.trans (he (T.shock n) (weightsToMultiplier w) _ hl).symm⟩

theorem markov_of_ce (hg : ∀ h, M.gamma h ≤ 2)
    (hce : ∃ z, CompetitiveEquilibrium M T z) : Statements.MarkovConclusion M T := by
  obtain ⟨P,hP,hv,hr⟩ := continuous_representation M T R hroot hg
  obtain ⟨z,hz⟩ := hce
  exact ⟨P,hP,hv,hr,z,hz,hr z hz⟩

end MarkovEquilibrium.PaperPolicy
