import Mathlib

/-! Smooth approximation in finite-dimensional real spaces by partitions of unity.
Local smooth selections taking values in pointwise convex sets can be glued. -/
noncomputable section
namespace MarkovEquilibrium.Degree
open Filter Set Metric
open scoped Topology Manifold ContDiff

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem smooth_selection (t : E → Set V) (ht : ∀ x, Convex ℝ (t x))
    (hl : ∀ x, ∃ f : E → V, ContDiff ℝ ∞ f ∧ ∀ᶠ y in 𝓝 x, f y ∈ t y) :
    ∃ G : E → V, ContDiff ℝ ∞ G ∧ ∀ x, G x ∈ t x := by
  have Hloc (x : E) : ∃ U ∈ 𝓝 x, ∃ g : E → V,
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ g U ∧ ∀ y ∈ U, g y ∈ t y := by
    obtain ⟨g,hg,hs⟩ := hl x
    exact ⟨{y | g y ∈ t y},hs,g,hg.contMDiff.contMDiffOn,fun _ h => h⟩
  obtain ⟨G,hG⟩ := exists_smooth_forall_mem_convex_of_local 𝓘(ℝ,E) ht Hloc
  exact ⟨G,G.contMDiff.contDiff,hG⟩

theorem smooth_approximation (F : E → V) (hc : Continuous F) {ε : ℝ} (he : 0 < ε) :
    ∃ G : E → V, ContDiff ℝ ∞ G ∧ ∀ x, dist (G x) (F x) < ε := by
  apply smooth_selection (fun x => ball (F x) ε) (fun _ => convex_ball _ _)
  intro x
  refine ⟨fun _ => F x,contDiff_const,?_⟩
  have h : Tendsto (fun y => dist (F x) (F y)) (𝓝 x) (𝓝 (dist (F x) (F x))) :=
    tendsto_const_nhds.dist hc.continuousAt
  exact h.eventually (gt_mem_nhds (by simpa using he))

/-- Prescribe the smooth selection on disjoint closed sets, provided the prescribed
functions are local selections there. -/
theorem smooth_prescribe {ι : Type*} [Finite ι]
    (t : E → Set V) (ht : ∀ x, Convex ℝ (t x))
    (K : ι → Set E) (hk : ∀ i, IsClosed (K i))
    (hd : ∀ (x : E) (i j : ι), x ∈ K i → x ∈ K j → i = j)
    (L : ι → E → V) (hs : ∀ i, ContDiff ℝ ∞ (L i))
    (hgood : ∀ i, ∀ x ∈ K i, ∀ᶠ y in 𝓝 x, L i y ∈ t y)
    (hother : ∀ x, (∀ i, x ∉ K i) → ∃ c : V, ∀ᶠ y in 𝓝 x, c ∈ t y) :
    ∃ G : E → V, ContDiff ℝ ∞ G ∧ (∀ x, G x ∈ t x) ∧ ∀ i, EqOn G (L i) (K i) := by
  classical
  let T (x : E) := {v | v ∈ t x ∧ ∀ i, x ∈ K i → v = L i x}
  have hT (x : E) : Convex ℝ (T x) := by
    intro a ha b hb u v hu hv huv
    refine ⟨ht x ha.1 hb.1 hu hv huv, fun i hi => ?_⟩
    rw [ha.2 i hi,hb.2 i hi,← add_smul,huv,one_smul]
  have hl (x : E) : ∃ f : E → V, ContDiff ℝ ∞ f ∧ ∀ᶠ y in 𝓝 x, f y ∈ T y := by
    have hlocal : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ K i → x ∈ K i := by
      apply eventually_all.mpr
      intro i
      by_cases h : x ∈ K i
      · exact Eventually.of_forall fun _ _ => h
      · filter_upwards [(hk i).isOpen_compl.mem_nhds h] with y hy
        exact fun hy' => (hy hy').elim
    by_cases h : ∃ i, x ∈ K i
    · obtain ⟨i,hi⟩ := h
      refine ⟨L i,hs i,?_⟩
      filter_upwards [hgood i x hi,hlocal] with y hy hy'
      exact ⟨hy,fun j hj => by rw [hd x i j hi (hy' j hj)]⟩
    · push_neg at h
      obtain ⟨c,hc⟩ := hother x h
      refine ⟨fun _ => c,contDiff_const,?_⟩
      filter_upwards [hc,hlocal] with y hy hy'
      exact ⟨hy,fun j hj => (h j (hy' j hj)).elim⟩
  obtain ⟨G,hG,hsel⟩ := smooth_selection T hT hl
  exact ⟨G,hG,fun x => (hsel x).1,fun i x hx => (hsel x).2 i hx⟩

/-- Smooth approximation retaining specified values on two disjoint closed sets. -/
theorem smooth_glue (F : E → V) (hc : Continuous F) (u v : Set E) (hu : IsClosed u)
    (hv : IsClosed v) (hd : Disjoint u v) (A B : E → V) (ha : ContDiff ℝ ∞ A)
    (hb : ContDiff ℝ ∞ B) {ε : ℝ} (he : 0 < ε) (hua : ∀ x ∈ u, dist (A x) (F x) < ε)
    (hvb : ∀ x ∈ v, dist (B x) (F x) < ε) :
    ∃ G : E → V, ContDiff ℝ ∞ G ∧ (∀ x, dist (G x) (F x) < ε) ∧
      Set.EqOn G A u ∧ Set.EqOn G B v := by
  let K : Bool → Set E := fun i => if i then u else v
  let L : Bool → E → V := fun i => if i then A else B
  have hk : ∀ i, IsClosed (K i) := by rintro (_|_) <;> [exact hv; exact hu]
  have hs : ∀ i, ContDiff ℝ ∞ (L i) := by rintro (_|_) <;> [exact hb; exact ha]
  have hdisj (x : E) (i j : Bool) (hi : x ∈ K i) (hj : x ∈ K j) : i = j := by
    cases i <;> cases j
    · rfl
    · exact (Set.disjoint_left.mp hd hj hi).elim
    · exact (Set.disjoint_left.mp hd hi hj).elim
    · rfl
  have hgood (i : Bool) (x : E) (hx : x ∈ K i) : ∀ᶠ y in 𝓝 x, L i y ∈ ball (F y) ε := by
    have h : dist (L i x) (F x) < ε := by cases i <;> [exact hvb x hx;exact hua x hx]
    exact ((hs i).continuous.dist hc).continuousAt.eventually (gt_mem_nhds h)
  have hother (x : E) (_ : ∀ i, x ∉ K i) : ∃ c : V, ∀ᶠ y in 𝓝 x, c ∈ ball (F y) ε := by
    refine ⟨F x,?_⟩
    have h : Tendsto (fun y => dist (F x) (F y)) (𝓝 x) (𝓝 (dist (F x) (F x))) :=
      tendsto_const_nhds.dist hc.continuousAt
    exact h.eventually (gt_mem_nhds (by simpa using he))
  obtain ⟨G,hG,hsel,hK⟩ := smooth_prescribe (fun x => ball (F x) ε)
    (fun _ => convex_ball _ _) K hk hdisj L hs hgood hother
  exact ⟨G,hG,hsel,hK true,hK false⟩

end MarkovEquilibrium.Degree
