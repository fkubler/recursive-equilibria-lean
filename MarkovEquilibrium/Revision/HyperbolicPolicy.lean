import MarkovEquilibrium.Revision.Hyperbolic
import MarkovEquilibrium.Revision.HyperbolicTelescoping
import MarkovEquilibrium.Revision.Every

/-! Theorem 6(ii). Common risk aversion above two and the geometric
mean condition on the two endowments imply continuation uniqueness. -/

noncomputable section
open scoped Topology
open Classical Filter
namespace MarkovEquilibrium.Revision.Hyperbolic
open Model Continuation PrimitiveBounds FiniteTruncation TruncationBridge
  InfiniteUniqueness FinitePrimitives

private theorem flow_identity {x y a d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hd : 0 < d) (b e : ℝ) :
    (1-y/x*(d^b/a^b))*(x^2*(a-e)) + (1-x/y*(a^b/d^b))*(y^2*(d-e)) =
      (x^2-x*y)*(a-e) + (y^2-x*y)*(d-e) + x*y*term b e a d := by
  unfold term
  field_simp [hx.ne', hy.ne', (Real.rpow_pos_of_pos ha b).ne', (Real.rpow_pos_of_pos hd b).ne']
  ring

variable {S J : Type*} [Fintype S] [Countable J]
variable {M : Economy Bool S} {T : EventTree M J} {μ : Bool → ℝ}
variable {z w : AllocationPrices Bool J} {b : ℝ}

theorem paired_flow (hz : InnerConfiguration M T μ z) (hw : InnerConfiguration M T μ w)
    (h : Bool) (hg : M.gamma h = 2*b) (n : J) :
    flow M T z w h n + flow M T w z h n =
    ((Real.sqrt (z.price n))^2 - Real.sqrt (z.price n) * Real.sqrt (w.price n)) *
      (z.consumption h n - M.floor h (T.shock n)) +
    ((Real.sqrt (w.price n))^2 - Real.sqrt (z.price n) * Real.sqrt (w.price n)) *
      (w.consumption h n - M.floor h (T.shock n)) +
    Real.sqrt (z.price n) * Real.sqrt (w.price n) *
      term b (M.floor h (T.shock n)) (z.consumption h n) (w.consumption h n) := by
  unfold flow
  rw [ratio_eq hz hw h hg,ratio_eq hw hz h hg]
  simpa only [Real.sq_sqrt (hz.price_pos n).le,Real.sq_sqrt (hw.price_pos n).le] using
    flow_identity (Real.sqrt_pos.mpr (hz.price_pos n)) (Real.sqrt_pos.mpr (hw.price_pos n))
      (hz.consumption_pos h n) (hw.consumption_pos h n) b (M.floor h (T.shock n))

theorem node_estimate (hz : InnerConfiguration M T μ z) (hw : InnerConfiguration M T μ w)
    (hb : 0 < b) (hg : ∀ h, M.gamma h = 2*b)
    (h : ∀ s, (1-1/b)*M.resources s ≤ 2*Real.sqrt (M.floor true s*M.floor false s))
    (n : J) :
    M.slack (T.shock n) * (Real.sqrt (z.price n) - Real.sqrt (w.price n))^2 ≤
      ∑ i, (flow M T z w i n + flow M T w z i n) := by
  let s := T.shock n
  let x := Real.sqrt (z.price n)
  let y := Real.sqrt (w.price n)
  let G := fun i => term b (M.floor i s) (z.consumption i n) (w.consumption i n)
  have hl : M.resources s - ∑ i, M.floor i s = M.slack s :=
    ContinuationAccounting.resources_sub_floor_sum M s
  have he : M.floor true s + M.floor false s ≤ M.resources s := by
    rw [Fintype.sum_bool] at hl
    linarith only [hl,show 0 < M.slack s from M.pledgeable_sum_pos s]
  have hh : 0 ≤ ∑ i, G i := by
    rw [Fintype.sum_bool]
    exact static_bound hb (M.floor_pos _ _) (M.floor_pos _ _) he (h s)
      (hz.consumption_pos _ _) (hz.consumption_pos _ _)
      (hw.consumption_pos _ _) (hw.consumption_pos _ _)
      (by rw [← Fintype.sum_bool (fun i => z.consumption i n),hz.clearing])
      (by rw [← Fintype.sum_bool (fun i => w.consumption i n),hw.clearing])
  have hq : 0 ≤ x*y*(∑ i, G i) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hh
  simp_rw [fun i => paired_flow hz hw i (hg i) n]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hz.clearing,hw.clearing,ContinuationAccounting.resources_sub_floor_sum]
  simp only [x,y,G,s] at hq
  linarith only [hq]

theorem price_eq (hz : InnerConfiguration M T μ z) (hw : InnerConfiguration M T μ w)
    (hb : 0 < b) (hg : ∀ h, M.gamma h = 2*b)
    (h : ∀ s, (1-1/b)*M.resources s ≤ 2*Real.sqrt (M.floor true s*M.floor false s)) :
    z.price = w.price := by
  let E := fun n => M.slack (T.shock n) * (Real.sqrt (z.price n) - Real.sqrt (w.price n))^2
  let err := fun (K : ℕ) (i : Bool) =>
    (∑ n : Node M T K, remTerm M T z w i K n) + ∑ n : Node M T K, remTerm M T w z i K n
  have herr : Tendsto (fun K => ∑ i, err K i) atTop (𝓝 0) := by
    have ht (i : Bool) : Tendsto (fun K => err K i) atTop (𝓝 0) := by
      simpa only [zero_add] using
        (rem_tends hz hw hb i (hg i)).add (rem_tends hw hz hb i (hg i))
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun i _ => ht i)
  have hcut (K : ℕ) : (∑ n : Node M T K, E n.val) ≤ ∑ i, err K i := by
    refine (Finset.sum_le_sum (fun n _ => node_estimate hz hw hb hg h n.val)).trans ?_
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_add_distrib]
    exact add_le_add (flow_le hz hw i K) (flow_le hw hz i K)
  have hE (n : J) : 0 ≤ E n := mul_nonneg (M.pledgeable_sum_pos _).le (sq_nonneg _)
  funext n
  have hle : ∀ᶠ K in atTop, E n ≤ ∑ i, err K i := by
    filter_upwards [eventually_ge_atTop (T.depth n)] with K hK
    have hn := (mem_truncationSet_iff M T K n).mpr hK
    exact (Finset.single_le_sum (fun i _ => hE i.val)
      (Finset.mem_univ (⟨n,hn⟩ : Node M T K))).trans (hcut K)
  have he : E n = 0 := le_antisymm (ge_of_tendsto herr hle) (hE n)
  have hh := sub_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp he).resolve_left (M.pledgeable_sum_pos _).ne'))
  exact (Real.sq_sqrt (hz.price_pos n).le).symm.trans
    ((congrArg (fun t : ℝ => t^2) hh).trans (Real.sq_sqrt (hw.price_pos n).le))

theorem inner_unique {γ : ℝ} (hγ : 2 < γ) (hg : ∀ h, M.gamma h = γ)
    (h : ∀ s, (1-2/γ)*M.resources s ≤ 2*Real.sqrt (M.floor true s*M.floor false s))
    (hz : InnerConfiguration M T μ z) (hw : InnerConfiguration M T μ w) : z = w := by
  have hb : 0 < γ/2 := by linarith
  have he : ∀ i, M.gamma i = 2*(γ/2) := fun i => (hg i).trans (by ring)
  have hp := price_eq hz hw hb he (by rwa [show (1:ℝ)/(γ/2) = 2/γ by ring])
  choose c ν hc using (fun K => finiteKKT_exists (economy M T μ hz.mu_pos K)
    (⟨fun n => z.price n.val, fun n => hz.price_pos n.val⟩ : PriceDomain (Node M T K)))
  have hd : ∀ K, FiniteKKT (economy M T μ hw.mu_pos K)
      (fun n => w.price n.val) (c K) (ν K) := by
    intro K
    simpa only [hp] using hc K
  have hc' : z.consumption = w.consumption := by
    funext i n
    exact tendsto_nhds_unique (finite_consumption_tendsto hz c ν hc i n)
      (finite_consumption_tendsto hw c ν hd i n)
  cases z
  cases w
  simp_all

/-- Theorem 6(ii), with no regularity or uniqueness hypothesis. -/
theorem theorem6_ii [TopologicalSpace S] [DiscreteTopology S]
    (M : Economy Bool S) (T : EventTree M J) {γ : ℝ}
    (hγ : 2 < γ) (hg : ∀ h, M.gamma h = γ)
    (h : ∀ s, (1-2/γ)*M.resources s ≤ 2*Real.sqrt (M.floor true s*M.floor false s)) :
    EveryFinite M T :=
  theorem6_of_unique M T (fun _ => inner_unique hγ hg h)

end MarkovEquilibrium.Revision.Hyperbolic
