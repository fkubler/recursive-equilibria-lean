import MarkovEquilibrium.Model

/-!
# Concrete infinite continuation problems and their limiting behavior

The continuation relation below is written directly in consumption, prices,
CRRA marginal utilities, and subtree present values.  No uniqueness or
closed-graph assumption is included in its definition.  Quantitative estimates
used in the limiting theorem are explicit hypotheses of that analytic lemma;
they must be established for an economic family before applying the lemma.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace MarkovEquilibrium
namespace Continuation

/-- The elementary nonnegative form of Fatou's lemma used below. -/
theorem summable_limit_of_uniform_bound {J : Type*}
    {f : ℕ → J → ℝ} {g : J → ℝ} {B : ℝ}
    (hnonneg : ∀ k n, 0 ≤ f k n)
    (hlim : ∀ n, Tendsto (fun k => f k n) atTop (𝓝 (g n)))
    (hsum : ∀ k, Summable (f k))
    (hbound : ∀ k, ∑' n, f k n ≤ B) :
    (∀ n, 0 ≤ g n) ∧ Summable g ∧ ∑' n, g n ≤ B := by
  have hg0 : ∀ n, 0 ≤ g n := fun n => ge_of_tendsto' (hlim n) (fun k => hnonneg k n)
  have hfinite : ∀ s : Finset J, ∑ n ∈ s, g n ≤ B := by
    intro s
    have hc : Tendsto (fun k => ∑ n ∈ s, f k n) atTop (𝓝 (∑ n ∈ s, g n)) :=
      tendsto_finset_sum s (fun n _ => hlim n)
    apply le_of_tendsto' hc
    intro k
    exact (Summable.sum_le_tsum s (fun n _ => hnonneg k n) (hsum k)).trans (hbound k)
  have hg : Summable g := summable_of_sum_le hg0 hfinite
  exact ⟨hg0, hg, hg.tsum_le_of_sum_le hfinite⟩

/-- Uniformly small tails, as finite complement sums, give convergence of
present values. Unlike pointwise geometric bounds, this formulation allows
arbitrary finite branching of the event tree. -/
theorem tendsto_tsum_of_uniform_tails {J : Type*}
    {f : ℕ → J → ℝ} {g : J → ℝ} {B : ℝ}
    (hlim : ∀ n, Tendsto (fun k => f k n) atTop (𝓝 (g n)))
    (hsum : ∀ k, Summable (fun n => ‖f k n‖))
    (hbound : ∀ k, ∑' n, ‖f k n‖ ≤ B)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ s : Finset J,
      ∀ k, (∑' n : {n // n ∉ s}, ‖f k n‖) ≤ ε) :
    Summable g ∧ Tendsto (fun k => ∑' n, f k n) atTop (𝓝 (∑' n, g n)) := by
  classical
  have hnlim : ∀ n, Tendsto (fun k => ‖f k n‖) atTop (𝓝 ‖g n‖) :=
    fun n => (hlim n).norm
  have hgnorm : Summable (fun n => ‖g n‖) :=
    (summable_limit_of_uniform_bound (fun k n => norm_nonneg _) hnlim hsum hbound).2.1
  have hg : Summable g := hgnorm.of_norm
  refine ⟨hg, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨s, hs⟩ := htail (ε / 3) (by linarith)
  have hg_tail : (∑' n : {n // n ∉ s}, ‖g n‖) ≤ ε / 3 := by
    exact (summable_limit_of_uniform_bound
      (fun k (n : {n // n ∉ s}) => norm_nonneg (f k n))
      (fun n => hnlim n) (fun k => (hsum k).subtype _)
      hs).2.2
  have hfinite : Tendsto (fun k => ∑ n ∈ s, f k n) atTop (𝓝 (∑ n ∈ s, g n)) :=
    tendsto_finset_sum s (fun n _ => hlim n)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hfinite (ε / 3) (by linarith)
  refine ⟨K, ?_⟩
  intro k hk
  have hfk : Summable (f k) := (hsum k).of_norm
  have hfdec := hfk.sum_add_tsum_subtype_compl s
  have hgdec := hg.sum_add_tsum_subtype_compl s
  have hft : ‖∑' n : {n // n ∉ s}, f k n‖ ≤ ε / 3 :=
    (norm_tsum_le_tsum_norm ((hsum k).subtype _)).trans (hs k)
  have hgt : ‖∑' n : {n // n ∉ s}, g n‖ ≤ ε / 3 :=
    (norm_tsum_le_tsum_norm (hgnorm.subtype _)).trans hg_tail
  have hfc : ‖(∑ n ∈ s, f k n) - ∑ n ∈ s, g n‖ < ε / 3 := by
    simpa only [Real.dist_eq, Real.norm_eq_abs] using hK k hk
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← hfdec, ← hgdec]
  calc
    ‖(∑ n ∈ s, f k n) + (∑' n : {n // n ∉ s}, f k n) -
      ((∑ n ∈ s, g n) + ∑' n : {n // n ∉ s}, g n)‖
      = ‖((∑ n ∈ s, f k n) - ∑ n ∈ s, g n) +
          ((∑' n : {n // n ∉ s}, f k n) - ∑' n : {n // n ∉ s}, g n)‖ := by
        congr 1 <;> ring
    _ ≤ ‖(∑ n ∈ s, f k n) - ∑ n ∈ s, g n‖ +
        ‖(∑' n : {n // n ∉ s}, f k n) - ∑' n : {n // n ∉ s}, g n‖ :=
      norm_add_le _ _
    _ ≤ ‖(∑ n ∈ s, f k n) - ∑ n ∈ s, g n‖ +
        (‖∑' n : {n // n ∉ s}, f k n‖ + ‖∑' n : {n // n ∉ s}, g n‖) := by
      gcongr
      exact norm_sub_le _ _
    _ < ε := by linarith


section EconomicContinuation

open Model
variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]

/-- The incoming multiplier at the root is the parameter; at another node it
is the parent's CRRA marginal value per unit of price. -/
def incomingQ (M : Economy H S) (T : EventTree M J) (μ : H → ℝ)
    (z : AllocationPrices H J) (h : H) (n : J) : ℝ := by
  classical
  exact if n = T.root then μ h else nodeQ M T z (T.parent n) h

/-- The concrete infinite inner KKT problem. Every subtree, including the
root, has its present-value floor. The multiplier drops are determined from
prices and consumption, rather than supplied by an abstract relation. -/
structure InnerConfiguration (M : Economy H S) (T : EventTree M J)
    (μ : H → ℝ) (z : AllocationPrices H J) : Prop where
  mu_pos : ∀ h, 0 < μ h
  price_pos : ∀ n, 0 < z.price n
  consumption_pos : ∀ h n, 0 < z.consumption h n
  clearing : ∀ n, ∑ h, z.consumption h n = M.resources (T.shock n)
  finite_present_value : Summable (fun n => z.price n * M.resources (T.shock n))
  wealth_nonneg : ∀ h n, 0 ≤ infiniteWealth M T h z.price (z.consumption h) n
  multiplier_drop : ∀ h n, nodeQ M T z n h ≤ incomingQ M T μ z h n
  complementarity : ∀ h n,
    (incomingQ M T μ z h n - nodeQ M T z n h) *
      infiniteWealth M T h z.price (z.consumption h) n = 0

theorem resources_nonneg (M : Economy H S) (s : S) : 0 ≤ M.resources s := by
  unfold Economy.resources Economy.endowment
  exact Finset.sum_nonneg (fun h _ =>
    add_nonneg (M.floor_pos h s).le (M.pledgeable_nonneg h s))

theorem floor_le_resources (M : Economy H S) (h : H) (s : S) :
    M.floor h s ≤ M.resources s := by
  have h1 : M.floor h s ≤ M.endowment h s := by
    unfold Economy.endowment
    linarith [M.pledgeable_nonneg h s]
  apply h1.trans
  exact Finset.single_le_sum
    (fun h _ => add_nonneg (M.floor_pos h s).le (M.pledgeable_nonneg h s))
    (Finset.mem_univ h)

theorem InnerConfiguration.consumption_le_resources
    {M : Economy H S} {T : EventTree M J} {μ : H → ℝ}
    {z : AllocationPrices H J} (hz : InnerConfiguration M T μ z) (h : H) (n : J) :
    z.consumption h n ≤ M.resources (T.shock n) := by
  rw [← hz.clearing n]
  exact Finset.single_le_sum (fun h _ => (hz.consumption_pos h n).le) (Finset.mem_univ h)

/-- The signed integrand of the actual subtree wealth. -/
def wealthIntegrand (M : Economy H S) (T : EventTree M J)
    (z : AllocationPrices H J) (h : H) (v n : J) : ℝ := by
  classical
  exact if T.toRootedTree.Ancestor v n then
    z.price n * (z.consumption h n - M.floor h (T.shock n)) else 0

theorem InnerConfiguration.wealthIntegrand_bound
    {M : Economy H S} {T : EventTree M J} {μ : H → ℝ}
    {z : AllocationPrices H J} (hz : InnerConfiguration M T μ z)
    (h : H) (v n : J) :
    ‖wealthIntegrand M T z h v n‖ ≤ z.price n * M.resources (T.shock n) := by
  classical
  have hp := (hz.price_pos n).le
  have hE := resources_nonneg M (T.shock n)
  have hc := hz.consumption_le_resources h n
  have hc0 := (hz.consumption_pos h n).le
  have he0 := (M.floor_pos h (T.shock n)).le
  have he := floor_le_resources M h (T.shock n)
  have hd : |z.consumption h n - M.floor h (T.shock n)| ≤ M.resources (T.shock n) := by
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold wealthIntegrand
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left hd hp
  · simpa using mul_nonneg hp hE

theorem InnerConfiguration.wealthIntegrand_norm_summable
    {M : Economy H S} {T : EventTree M J} {μ : H → ℝ}
    {z : AllocationPrices H J} (hz : InnerConfiguration M T μ z) (h : H) (v : J) :
    Summable (fun n => ‖wealthIntegrand M T z h v n‖) :=
  Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (hz.wealthIntegrand_bound h v) hz.finite_present_value

/-- Subtree present values are continuous along a pointwise convergent family
with uniformly bounded aggregate present value and uniformly small aggregate
PV tails. All consumption bounds used here follow from market clearing. -/
theorem wealth_tendsto_of_uniform_tails
    {M : Economy H S} {T : EventTree M J} {μ : ℕ → H → ℝ}
    {z : ℕ → AllocationPrices H J} {z₀ : AllocationPrices H J} {B : ℝ}
    (hz : ∀ k, InnerConfiguration M T (μ k) (z k))
    (hp : ∀ n, Tendsto (fun k => (z k).price n) atTop (𝓝 (z₀.price n)))
    (hc : ∀ h n, Tendsto (fun k => (z k).consumption h n) atTop (𝓝 (z₀.consumption h n)))
    (hbound : ∀ k, ∑' n, (z k).price n * M.resources (T.shock n) ≤ B)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ s : Finset J, ∀ k,
      (∑' n : {n // n ∉ s}, (z k).price n * M.resources (T.shock n)) ≤ ε)
    (h : H) (v : J) :
    Tendsto (fun k => infiniteWealth M T h (z k).price ((z k).consumption h) v)
      atTop (𝓝 (infiniteWealth M T h z₀.price (z₀.consumption h) v)) := by
  classical
  have hpoint : ∀ n, Tendsto (fun k => wealthIntegrand M T (z k) h v n)
      atTop (𝓝 (wealthIntegrand M T z₀ h v n)) := by
    intro n
    unfold wealthIntegrand
    split_ifs
    · exact (hp n).mul ((hc h n).sub tendsto_const_nhds)
    · exact tendsto_const_nhds
  have hnorm : ∀ k, Summable (fun n => ‖wealthIntegrand M T (z k) h v n‖) :=
    fun k => (hz k).wealthIntegrand_norm_summable h v
  have hnbound : ∀ k, ∑' n, ‖wealthIntegrand M T (z k) h v n‖ ≤ B := by
    intro k
    exact (Summable.tsum_le_tsum ((hz k).wealthIntegrand_bound h v)
      (hnorm k) (hz k).finite_present_value).trans (hbound k)
  have hntail : ∀ ε : ℝ, 0 < ε → ∃ s : Finset J, ∀ k,
      (∑' n : {n // n ∉ s}, ‖wealthIntegrand M T (z k) h v n‖) ≤ ε := by
    intro ε hε
    obtain ⟨s, hs⟩ := htail ε hε
    refine ⟨s, fun k => ?_⟩
    exact (Summable.tsum_le_tsum (fun (n : {n // n ∉ s}) => (hz k).wealthIntegrand_bound h v n)
      ((hnorm k).subtype _) ((hz k).finite_present_value.subtype _)).trans (hs k)
  simpa only [infiniteWealth, wealthIntegrand] using
    (tendsto_tsum_of_uniform_tails hpoint hnorm hnbound hntail).2


/-- The CRRA marginal-value formula is continuous at strictly positive prices
and consumptions; this is proved, not an assumed compatibility property. -/
theorem nodeQ_tendsto
    {M : Economy H S} {T : EventTree M J}
    {z : ℕ → AllocationPrices H J} {z₀ : AllocationPrices H J}
    (hp : ∀ n, Tendsto (fun k => (z k).price n) atTop (𝓝 (z₀.price n)))
    (hc : ∀ h n, Tendsto (fun k => (z k).consumption h n) atTop (𝓝 (z₀.consumption h n)))
    (hp₀ : ∀ n, 0 < z₀.price n) (hc₀ : ∀ h n, 0 < z₀.consumption h n)
    (h : H) (n : J) :
    Tendsto (fun k => nodeQ M T (z k) n h) atTop (𝓝 (nodeQ M T z₀ n h)) := by
  unfold nodeQ
  exact ((hc h n).rpow_const (Or.inl (ne_of_gt (hc₀ h n)))).const_mul
    (utilityWeight M T h n) |>.div (hp n) (ne_of_gt (hp₀ n))

/-- A positive pointwise limit of concrete inner configurations is again an
inner configuration, provided the aggregate PV masses are bounded and tight.
In particular the subtree-floor inequalities and complementary products are
closed as a theorem about their defining infinite sums. -/
theorem innerConfiguration_limit
    {M : Economy H S} {T : EventTree M J}
    {μ : ℕ → H → ℝ} {μ₀ : H → ℝ}
    {z : ℕ → AllocationPrices H J} {z₀ : AllocationPrices H J} {B : ℝ}
    (hz : ∀ k, InnerConfiguration M T (μ k) (z k))
    (hμ : ∀ h, Tendsto (fun k => μ k h) atTop (𝓝 (μ₀ h)))
    (hp : ∀ n, Tendsto (fun k => (z k).price n) atTop (𝓝 (z₀.price n)))
    (hc : ∀ h n, Tendsto (fun k => (z k).consumption h n) atTop (𝓝 (z₀.consumption h n)))
    (hμ₀ : ∀ h, 0 < μ₀ h)
    (hp₀ : ∀ n, 0 < z₀.price n)
    (hc₀ : ∀ h n, 0 < z₀.consumption h n)
    (hbound : ∀ k, ∑' n, (z k).price n * M.resources (T.shock n) ≤ B)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ s : Finset J, ∀ k,
      (∑' n : {n // n ∉ s}, (z k).price n * M.resources (T.shock n)) ≤ ε) :
    InnerConfiguration M T μ₀ z₀ := by
  classical
  have hq := nodeQ_tendsto (M := M) (T := T) hp hc hp₀ hc₀
  have hi : ∀ h n, Tendsto (fun k => incomingQ M T (μ k) (z k) h n)
      atTop (𝓝 (incomingQ M T μ₀ z₀ h n)) := by
    intro h n
    unfold incomingQ
    split_ifs
    · exact hμ h
    · exact hq h (T.parent n)
  have hw := wealth_tendsto_of_uniform_tails hz hp hc hbound htail
  refine ⟨hμ₀, hp₀, hc₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hf : Tendsto (fun k => ∑ h, (z k).consumption h n)
        atTop (𝓝 (∑ h, z₀.consumption h n)) :=
      tendsto_finset_sum Finset.univ (fun h _ => hc h n)
    have heq : (fun k => ∑ h, (z k).consumption h n) =
        (fun _ : ℕ => M.resources (T.shock n)) :=
      funext (fun k => (hz k).clearing n)
    rw [heq] at hf
    exact tendsto_nhds_unique hf tendsto_const_nhds
  · exact (summable_limit_of_uniform_bound
      (fun k n => mul_nonneg ((hz k).price_pos n).le (resources_nonneg M (T.shock n)))
      (fun n => (hp n).mul_const (M.resources (T.shock n)))
      (fun k => (hz k).finite_present_value) hbound).2.1
  · intro h n
    exact ge_of_tendsto' (hw h n) (fun k => (hz k).wealth_nonneg h n)
  · intro h n
    exact le_of_tendsto_of_tendsto' (hq h n) (hi h n) (fun k => (hz k).multiplier_drop h n)
  · intro h n
    have hcomp := ((hi h n).sub (hq h n)).mul (hw h n)
    have heq : (fun k =>
        (incomingQ M T (μ k) (z k) h n - nodeQ M T (z k) n h) *
          infiniteWealth M T h (z k).price ((z k).consumption h) n) =
        (fun _ : ℕ => (0 : ℝ)) := funext (fun k => (hz k).complementarity h n)
    rw [heq] at hcomp
    exact tendsto_nhds_unique hcomp tendsto_const_nhds

/-- The preceding theorem also derives strict positivity of the limit when
coordinatewise positive lower estimates are available. These estimates may
depend on the household and node; a false uniform-in-history bound is not
required. -/
theorem innerConfiguration_limit_of_lower_bounds
    {M : Economy H S} {T : EventTree M J}
    {μ : ℕ → H → ℝ} {μ₀ : H → ℝ}
    {z : ℕ → AllocationPrices H J} {z₀ : AllocationPrices H J} {B : ℝ}
    {μLower : H → ℝ} {pLower : J → ℝ} {cLower : H → J → ℝ}
    (hz : ∀ k, InnerConfiguration M T (μ k) (z k))
    (hμ : ∀ h, Tendsto (fun k => μ k h) atTop (𝓝 (μ₀ h)))
    (hp : ∀ n, Tendsto (fun k => (z k).price n) atTop (𝓝 (z₀.price n)))
    (hc : ∀ h n, Tendsto (fun k => (z k).consumption h n) atTop (𝓝 (z₀.consumption h n)))
    (hμLower : ∀ h, 0 < μLower h) (hμBound : ∀ k h, μLower h ≤ μ k h)
    (hpLower : ∀ n, 0 < pLower n) (hpBound : ∀ k n, pLower n ≤ (z k).price n)
    (hcLower : ∀ h n, 0 < cLower h n)
    (hcBound : ∀ k h n, cLower h n ≤ (z k).consumption h n)
    (hbound : ∀ k, ∑' n, (z k).price n * M.resources (T.shock n) ≤ B)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ s : Finset J, ∀ k,
      (∑' n : {n // n ∉ s}, (z k).price n * M.resources (T.shock n)) ≤ ε) :
    InnerConfiguration M T μ₀ z₀ :=
  innerConfiguration_limit hz hμ hp hc
    (fun h => (hμLower h).trans_le (ge_of_tendsto' (hμ h) (fun k => hμBound k h)))
    (fun n => (hpLower n).trans_le (ge_of_tendsto' (hp n) (fun k => hpBound k n)))
    (fun h n => (hcLower h n).trans_le (ge_of_tendsto' (hc h n) (fun k => hcBound k h n)))
    hbound htail


/-- The ordinary product topology for incoming multipliers, node prices, and
node consumptions. -/
abbrev Coordinates (H J : Type*) := (H → ℝ) × (J → ℝ) × (H → J → ℝ)

def Coordinates.allocation (x : Coordinates H J) : AllocationPrices H J :=
  ⟨x.2.1, x.2.2⟩

/-- A quantitatively controlled portion of the *concrete* KKT graph. Bounds
are numeric data. They contain no uniqueness, closedness, or CE assertion. -/
def controlledConfigurations (M : Economy H S) (T : EventTree M J)
    (μLower μUpper : H → ℝ) (pLower pUpper : J → ℝ) (cLower : H → J → ℝ)
    (B : ℝ) (F : ℕ → Finset J) (τ : ℕ → ℝ) : Set (Coordinates H J) :=
  {x | InnerConfiguration M T x.1 x.allocation ∧
    (∀ h, μLower h ≤ x.1 h ∧ x.1 h ≤ μUpper h) ∧
    (∀ n, pLower n ≤ x.2.1 n ∧ x.2.1 n ≤ pUpper n) ∧
    (∀ h n, cLower h n ≤ x.2.2 h n) ∧
    (∑' n, x.2.1 n * M.resources (T.shock n)) ≤ B ∧
    ∀ K, (∑' n : {n // n ∉ F K}, x.2.1 n * M.resources (T.shock n)) ≤ τ K}

/-- Closedness of the actual controlled KKT graph follows from the defining
price/consumption equations and finite PV tail estimates. -/
theorem isClosed_controlledConfigurations
    (M : Economy H S) (T : EventTree M J)
    (μLower μUpper : H → ℝ) (pLower pUpper : J → ℝ) (cLower : H → J → ℝ)
    (B : ℝ) (F : ℕ → Finset J) (τ : ℕ → ℝ)
    (hμLower : ∀ h, 0 < μLower h) (hpLower : ∀ n, 0 < pLower n)
    (hcLower : ∀ h n, 0 < cLower h n) (hτ : Tendsto τ atTop (𝓝 0)) :
    IsClosed (controlledConfigurations M T μLower μUpper pLower pUpper cLower B F τ) := by
  apply isSeqClosed_iff_isClosed.mp
  intro x x₀ hx hxlim
  have hμ : ∀ h, Tendsto (fun k => (x k).1 h) atTop (𝓝 (x₀.1 h)) :=
    tendsto_pi_nhds.mp ((continuous_fst.tendsto x₀).comp hxlim)
  have hp : ∀ n, Tendsto (fun k => (x k).2.1 n) atTop (𝓝 (x₀.2.1 n)) :=
    tendsto_pi_nhds.mp ((continuous_fst.comp continuous_snd).tendsto x₀ |>.comp hxlim)
  have hc : ∀ h n, Tendsto (fun k => (x k).2.2 h n) atTop (𝓝 (x₀.2.2 h n)) :=
    fun h => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ((continuous_snd.comp continuous_snd).tendsto x₀ |>.comp hxlim) h)
  have htight : ∀ ε : ℝ, 0 < ε → ∃ s : Finset J, ∀ k,
      (∑' n : {n // n ∉ s}, (x k).2.1 n * M.resources (T.shock n)) ≤ ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := ((tendsto_order.mp hτ).2 ε hε).exists
    exact ⟨F K, fun k => ((hx k).2.2.2.2.2 K).trans hK.le⟩
  have hz₀ : InnerConfiguration M T x₀.1 x₀.allocation :=
    innerConfiguration_limit_of_lower_bounds (fun k => (hx k).1) hμ hp hc
      hμLower (fun k h => ((hx k).2.1 h).1)
      hpLower (fun k n => ((hx k).2.2.1 n).1)
      hcLower (fun k h n => (hx k).2.2.2.1 h n)
      (fun k => (hx k).2.2.2.2.1) htight
  refine ⟨hz₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact ⟨ge_of_tendsto' (hμ h) (fun k => ((hx k).2.1 h).1),
      le_of_tendsto' (hμ h) (fun k => ((hx k).2.1 h).2)⟩
  · intro n
    exact ⟨ge_of_tendsto' (hp n) (fun k => ((hx k).2.2.1 n).1),
      le_of_tendsto' (hp n) (fun k => ((hx k).2.2.1 n).2)⟩
  · intro h n
    exact ge_of_tendsto' (hc h n) (fun k => (hx k).2.2.2.1 h n)
  · exact (summable_limit_of_uniform_bound
      (fun k n => mul_nonneg ((hx k).1.price_pos n).le (resources_nonneg M (T.shock n)))
      (fun n => (hp n).mul_const (M.resources (T.shock n)))
      (fun k => (hx k).1.finite_present_value) (fun k => (hx k).2.2.2.2.1)).2.2
  · intro K
    exact (summable_limit_of_uniform_bound
      (fun k (n : {n // n ∉ F K}) =>
        mul_nonneg ((hx k).1.price_pos n).le (resources_nonneg M (T.shock n)))
      (fun n => (hp n).mul_const (M.resources (T.shock n)))
      (fun k => (hx k).1.finite_present_value.subtype _)
      (fun k => (hx k).2.2.2.2.2 K)).2.2

/-- Diagonal compactness is also derived: the controlled KKT graph is a
closed subset of an explicitly given product of real compact intervals. -/
theorem isCompact_controlledConfigurations
    (M : Economy H S) (T : EventTree M J)
    (μLower μUpper : H → ℝ) (pLower pUpper : J → ℝ) (cLower : H → J → ℝ)
    (B : ℝ) (F : ℕ → Finset J) (τ : ℕ → ℝ)
    (hμLower : ∀ h, 0 < μLower h) (hpLower : ∀ n, 0 < pLower n)
    (hcLower : ∀ h n, 0 < cLower h n) (hτ : Tendsto τ atTop (𝓝 0)) :
    IsCompact (controlledConfigurations M T μLower μUpper pLower pUpper cLower B F τ) := by
  let boxμ : Set (H → ℝ) := {μ | ∀ h, μ h ∈ Set.Icc (μLower h) (μUpper h)}
  let boxp : Set (J → ℝ) := {p | ∀ n, p n ∈ Set.Icc (pLower n) (pUpper n)}
  let boxc : Set (H → J → ℝ) :=
    {c | ∀ h n, c h n ∈ Set.Icc (cLower h n) (M.resources (T.shock n))}
  have hboxμ : IsCompact boxμ := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hboxp : IsCompact boxp := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hboxc : IsCompact boxc :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_Icc))
  apply (hboxμ.prod (hboxp.prod hboxc)).of_isClosed_subset
    (isClosed_controlledConfigurations M T μLower μUpper pLower pUpper cLower B F τ
      hμLower hpLower hcLower hτ)
  intro x hx
  refine ⟨hx.2.1, hx.2.2.1, ?_⟩
  intro h n
  exact ⟨hx.2.2.2.1 h n, hx.1.consumption_le_resources h n⟩

end EconomicContinuation
end Continuation
end MarkovEquilibrium
