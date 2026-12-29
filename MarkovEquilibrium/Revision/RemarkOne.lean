import MarkovEquilibrium.Revision.FloorEndpoints
import MarkovEquilibrium.Revision.CentralBounds
import MarkovEquilibrium.Revision.CentralEconomy

/-! Section 5.3 of the revised paper. The interval test in Remark 1
implies the full uniform-policy conclusion, and the interval test itself
persists under perturbations. We also record the numerical example in
Corollary 1(iv), and the max/min formulation of Theorem 2. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Floor
open Model TwoPath TwoAcyclic Statements Filter Set Real
open scoped Topology
variable {X S : Type*} [TopologicalSpace X] [Fintype S]
variable (M : Economy Bool S)

/-- There is a compact interval with the endpoint signs (47) on
which (18) holds for a continuous function with values in [0,1]. -/
def Criterion : Prop :=
  ∃ l u : ℝ, l < u ∧ Endpoint M false l ∧ Endpoint M true u ∧
    ∃ η : ℝ → ℝ, ContinuousOn η (Icc l u) ∧ (∀ k ∈ Icc l u, η k ∈ Icc (0:ℝ) 1) ∧
      (econ M).FloorSigns (Icc l u) η

theorem criterion_open {D : X → Economy Bool S} (h : ContinuousData D)
    (cb : Continuous (fun x => (D x).beta)) :
    IsOpen {x | Criterion (D x)} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨l,u,lu,low,high,η,cη,bη,signs⟩
  filter_upwards [(endpoint_open false h cb l).mem_nhds (x := x) low,
    (endpoint_open true h cb u).mem_nhds (x := x) high,
    (signs_open h lu.le cη).mem_nhds (x := x) signs] with y hy hz hw
  exact ⟨l,u,lu,hy,hz,η,cη,bη,hw⟩

theorem constant_signs (he : ∀ s t, (econ M).τ s = (econ M).τ t) (i : S) :
    (econ M).FloorSigns univ ((econ M).χ i) := by
  let d := econ M
  have h := d.static_eq
  intro s k _
  have e : d.χ i k = d.χ s k := (TwoCriterion.strictAnti_F
    (one_div_pos.mpr d.hg₁) (one_div_pos.mpr d.hg₂)).injOn (h i k).1 (h s k).1
    (by rw [(h i k).2,(h s k).2,show d.τ i = d.τ s from he i s])
  change (econ M).χ i k = (econ M).χ s k at e
  simp only [e,sub_self,zero_mul,add_zero,sub_zero]
  exact ⟨d.D_pos s k,d.D_pos s k⟩

/-- Section 5.3, after (17), with pairwise inequalities equivalent to
the max/min resource ratio. -/
theorem example_two_four (g₁ : M.gamma false = 2) (g₂ : M.gamma true = 4)
    (ht : ∀ s t, M.taste true s / M.taste false s = M.taste true t / M.taste false t)
    (hw : ∀ s t, M.resources s / M.resources t ≤ 128/3) : Test M := by
  apply (test_iff_spread M (by rw [g₁,g₂]; norm_num)).2
  intro s t
  simp only [TwoSharing.Economy.τ,econ,g₁,g₂,threshold_two_four,ht s t]
  have hs : 0 < M.resources s := (econ M).hE s
  have hu : 0 < M.resources t := (econ M).hE t
  rw [show (2:ℝ)-4 = -((2:ℕ):ℝ) by norm_num,Real.rpow_neg hs.le,Real.rpow_neg hu.le,
      Real.rpow_natCast,Real.rpow_natCast]
  calc
    _ = (M.resources t / M.resources s)^2 := by
      have a := M.taste_pos false t
      have b := M.taste_pos true t
      field_simp
      ring
    _ ≤ (128/3:ℝ)^2 := pow_le_pow_left₀ (div_pos hu hs).le (hw t s) 2
    _ = 16384/9 := by norm_num

variable [Nonempty S]

/-- In the notation of (14), the pairwise formulation is the same
as the inequality between the two finite extrema. -/
theorem test_iff_extrema : Test M ↔ ∀ k,
    max 0 (Finset.univ.sup' Finset.univ_nonempty
      (fun s => (1-1/M.gamma false)*(econ M).χ s k)) ≤
    min 1 (Finset.univ.inf' Finset.univ_nonempty
      (fun t => 1/M.gamma true+(1-1/M.gamma true)*(econ M).χ t k)) := by
  constructor
  · intro h k
    obtain ⟨s,_,a⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun s => (1-1/M.gamma false)*(econ M).χ s k)
    obtain ⟨t,_,b⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun t => 1/M.gamma true+(1-1/M.gamma true)*(econ M).χ t k)
    rw [a,b]
    exact h k s t
  · intro h k s t
    exact (max_le_max le_rfl (Finset.le_sup' _ (Finset.mem_univ s))).trans
      ((h k).trans (min_le_min le_rfl (Finset.inf'_le _ (Finset.mem_univ t))))

theorem of_global {η : ℝ → ℝ} (cη : Continuous η)
    (bη : ∀ k, η k ∈ Icc (0:ℝ) 1) (hs : (econ M).FloorSigns univ η) :
    Criterion M := by
  obtain ⟨b⟩ := Central.box (Central.economy (econ M) M.transition_sum)
  obtain ⟨x,y,z⟩ := b.order (Classical.arbitrary S)
  exact ⟨b.lo,b.hi,x.trans (y.trans z),⟨b.M,b.pos.le,b.vx,b.shortX⟩,
    ⟨b.M,b.pos.le,b.wy,b.shortY⟩,η,cη.continuousOn,fun k _ => bη k,fun s k _ => hs s k trivial⟩

/-- The original test implies the interval criterion of Remark 1. -/
theorem of_test (ht : Test M) : Criterion M := by
  let d := econ M
  obtain ⟨η,cη,bη,hη⟩ := TwoCriterion.continuous_selector (one_div_pos.mpr d.hg₁)
    (one_div_pos.mpr d.hg₂) d.static_eq ht d.χ_cont
  exact of_global M cη bη fun s k _ => d.strict_signs (hη s k).1 (hη s k).2

/-- For constant adjusted relative tastes the explicit choice is η = χ. -/
theorem of_constant (he : ∀ s t, (econ M).τ s = (econ M).τ t) : Criterion M := by
  let i := Classical.arbitrary S
  exact of_global M ((econ M).χ_cont i)
    (fun k => Ioo_subset_Icc_self (((econ M).static_eq i k).1)) (constant_signs M he i)

variable [TopologicalSpace S] [DiscreteTopology S]

/-- One policy is selected before choosing a division of the pledgeable
endowment, a countable tree, or its initial shock. The realized normalized
weight vectors form a set of size at most 2 |S| - 1. -/
def Uniform : Prop :=
  ∃ P, Continuous P ∧ (∀ y, ValidObservation (P y)) ∧
    ∀ N : Economy Bool S, econ N = econ M → ∀ {J : Type*} [Countable J] (T : EventTree N J),
      ∃ z, PaperCE.Equilibrium N T z ∧ Represents N T P z ∧
        SupportBound N T z (2 * Fintype.card S - 1)

/-- Remark 1 with the uniformity of Theorem 2 and the count of Theorem 5(b). -/
theorem uniform (h : Criterion M) : Uniform M := by
  obtain ⟨l,u,lu,⟨M₁,n₁,c₁,low⟩,⟨M₂,n₂,c₂,high⟩,η,cη,bη,signs⟩ := h
  have hc : Continuous (η ∘ clamp l u) :=
    cη.comp_continuous (clamp_continuous l u) (clamp_mem lu.le)
  have hs : (econ M).FloorSigns (Icc l u) (η ∘ clamp l u) := by
    intro s k hk
    simp only [Function.comp_apply,clamp_fixed hk]
    exact signs s k hk
  obtain ⟨ψ,φ,_,_,hp,hψ,hφ,hg⟩ := (econ M).local_factors (convex_Icc _ _) hc
    (fun k => bη _ (clamp_mem lu.le k)) hs
  obtain ⟨B,sol⟩ := (econ M).selection_local M.transition_sum lu ⟨n₁,n₂⟩
    (fun s k => ⟨c₁ s k,c₂ s k⟩) low high hp hψ hφ (fun s => (hg s).2)
  refine ⟨policy M B,policy_cont M B,valid_policy M B,?_⟩
  intro N he J _ T
  rw [← policy_congr M N he B]
  obtain ⟨z,hz,hr,hf,_⟩ := lemma10 N T B (by rw [he]; exact sol)
  exact ⟨z,hz,hr,hf⟩

theorem theorem2 (h : Test M) : Uniform M :=
  uniform M (of_test M h)

/-- The full conclusion holds throughout the open set of parameters
satisfying the weaker criterion. The transition matrix is unrestricted
and need not vary continuously. -/
theorem nearby {D : X → Economy Bool S} (h : ContinuousData D)
    (cb : Continuous (fun x => (D x).beta)) (x : X) (hx : Criterion (D x)) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, Uniform (D y) :=
  ⟨_,criterion_open h cb,hx,fun y hy => uniform (D y) hy⟩

/-- The last assertion of Remark 1. The explicit neighborhood in
adjusted relative tastes also allows arbitrary changes in β. -/
theorem near_constant {D : X → Economy Bool S} (h : ContinuousData D)
    (x : X) (he : ∀ s t, (econ (D x)).τ s = (econ (D x)).τ t) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, Uniform (D y) :=
  ⟨_,small_open D h,small_of_constant _ he,fun y hy =>
    theorem2 (D y) (test_of_spread _ fun s t => (hy s t).le)⟩

/-- A two-shock family at the boundary of (16), with common exponent 3.
The parameter is the high relative taste whenever it exceeds 1. -/
def family (x : ℝ) : Economy Bool Bool where
  beta := 1/2
  beta_pos := by norm_num
  beta_lt_one := by norm_num
  gamma := fun _ => 3
  gamma_pos := by intro; norm_num
  taste := fun i s => if i && s then max 1 x else 1
  taste_pos := by
    intro i s
    split
    · exact zero_lt_one.trans_le (le_max_left _ _)
    exact zero_lt_one
  floor := fun _ _ => 1
  floor_pos := fun _ _ => zero_lt_one
  pledgeable := fun _ _ => 1
  pledgeable_nonneg := fun _ _ => zero_le_one
  pledgeable_sum_pos := by intro; norm_num [Fintype.sum_bool]
  transition := fun _ _ => 1/2
  transition_nonneg := by intros; norm_num
  transition_sum := by intro; norm_num [Fintype.sum_bool]

theorem family_test : Test (family 729) := by
  apply (test_iff_common _ rfl (show (2:ℝ) < 3 by norm_num)).mpr
  intro s t
  cases s <;> cases t <;> norm_num [family,threshold_three]

/-- Strictness of the relaxation. On an interval immediately above the
sharp bound 729 the old test fails, while the weaker test and the
full uniform equilibrium conclusion continue to hold. -/
theorem beyond_threshold :
    ∀ᶠ x in 𝓝[>] (729:ℝ), 729 < x ∧ ¬Test (family x) ∧ Criterion (family x) ∧ Uniform (family x) := by
  have h : ContinuousData family := by
    refine ⟨fun _ => continuous_const,?_,fun _ _ => continuous_const,fun _ _ => continuous_const⟩
    intro i s
    cases i <;> cases s <;> simp only [family,Bool.false_and,Bool.true_and,
      Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have hx : ∀ᶠ x in 𝓝 (729:ℝ), Criterion (family x) :=
    (criterion_open h continuous_const).eventually_mem (x := (729:ℝ)) (of_test _ family_test)
  filter_upwards [(show ∀ᶠ x in 𝓝[>] (729:ℝ), 729 < x from self_mem_nhdsWithin),
    hx.filter_mono nhdsWithin_le_nhds] with x lt hc
  refine ⟨lt,?_,hc,uniform _ hc⟩
  intro ht
  have hb := (test_iff_common (family x) rfl (show (2:ℝ) < 3 by norm_num)).mp ht true false
  change (max 1 x / 1) / (1 / 1) ≤ ((3:ℝ)/(3-2))^((2:ℝ)*3) at hb
  rw [threshold_three,div_one,div_one,div_one] at hb
  exact (not_le.mpr lt) ((le_max_right _ _).trans hb)

theorem strict_relaxation :
    ∃ x : ℝ, 729 < x ∧ ¬Test (family x) ∧ Criterion (family x) ∧ Uniform (family x) :=
  beyond_threshold.exists

end MarkovEquilibrium.Revision.Floor
