import MarkovEquilibrium.DegreeConstruction

/-! A degree obstruction for the correction in Appendix C.2.
We use the global degree of the residual. A bounded correction whose
fixed points all locally expand one coordinate and collapse the others
would give degree both one and nonpositive. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Central.Index
open Set Filter Topology FinitePrimitives Degree
open scoped Classical
variable {N : Type*} [Fintype N]

omit [Fintype N] in
lemma homotopy (F : (N → ℝ) → (N → ℝ)) (c : Continuous F)
    (bound : ∃ B : ℝ, ∀ z i, |F z i| ≤ B) :
    CompactZeroHomotopy id (fun z => z - F z) := by
  obtain ⟨B,hB⟩ := bound
  refine ⟨fun z => z.2 - z.1 • F z.2,
    continuous_snd.sub (continuous_fst.smul (c.comp continuous_snd)),
    fun z => by simp,fun z => by simp,Icc (fun _ => -B) (fun _ => B),isCompact_Icc,?_⟩
  intro t ht z eq
  have hb (i : N) : -B ≤ z i ∧ z i ≤ B := by
    apply abs_le.mp
    have h : z i = t * F z i := congrFun (sub_eq_zero.mp eq) i
    rw [h,abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hB z i)
  exact ⟨fun i => (hb i).1,fun i => (hb i).2⟩

lemma sign (F : (N → ℝ) → (N → ℝ)) (z : N → ℝ) (i : N)
    (h : ∀ᶠ y in 𝓝 z, F y i = 2 * y i - z i ∧ ∀ j, j ≠ i → F y j = z j) :
    DifferentiableAt ℝ (fun y => y - F y) z ∧ jacDet (fun y => y - F y) z = -1 := by
  let w := fun j : N => if j = i then (-1 : ℝ) else 1
  let P := fun j : N => (ContinuousLinearMap.proj j : (N → ℝ) →L[ℝ] ℝ)
  let A := ContinuousLinearMap.pi (fun j => w j • P j)
  have ha (x : N → ℝ) (j : N) : A x j = w j * x j := rfl
  have eq : (fun y => y - F y) =ᶠ[𝓝 z] fun y => A y - A z := by
    filter_upwards [h] with y hy
    ext j
    simp only [Pi.sub_apply,ha]
    by_cases e : j = i
    · subst j; simp only [hy.1,w,if_true]; ring
    · simp [hy.2 j e,w,e]
  have hd : HasFDerivAt (fun y => y - F y) A z :=
    (A.hasFDerivAt.sub_const (A z)).congr_of_eventuallyEq eq
  refine ⟨hd.differentiableAt,?_⟩
  have hm : LinearMap.toMatrix' A.toLinearMap = Matrix.diagonal w := by
    ext a b
    rw [LinearMap.toMatrix'_apply]
    change A (fun j => if j = b then 1 else 0) a = _
    rw [ha]
    by_cases e : a = b
    · subst b; simp
    · simp [e]
  rw [jacDet,hd.fderiv,← LinearMap.det_toMatrix',hm,Matrix.det_diagonal,
    Finset.prod_eq_single i]
  · simp [w]
  · intro j _ e
    simp [w,e]
  · simp

theorem obstruction_at (F : (N → ℝ) → (N → ℝ)) (c : Continuous F)
    (bound : ∃ B : ℝ, ∀ z i, |F z i| ≤ B)
    (localform : ∀ z, F z = z → ∃ i, ∀ᶠ y in 𝓝 z,
      F y i = 2 * y i - z i ∧ ∀ j, j ≠ i → F y j = z j) : False := by
  let G := fun z => z - F z
  have hom := homotopy F c bound
  have hd : ∀ z, G z = 0 → DifferentiableAt ℝ G z ∧ jacDet G z = -1 := by
    intro z h
    obtain ⟨i,hi⟩ := localform z (sub_eq_zero.mp h).symm
    exact sign F z i hi
  have hs : SimpleZeros G := by
    intro z hz
    exact ⟨(hd z hz).1,by rw [(hd z hz).2]; norm_num⟩
  obtain ⟨s,mem,eq⟩ := signed_index_sum (hom_good hom).2.1 (hom_good hom).2.2 hs
  have one : degree G = 1 := (invariance hom).symm.trans (normalization N)
  have bad : degree G ≤ 0 := by
    rw [← eq]
    apply Finset.sum_nonpos
    intro z hz
    rw [(hd z ((mem z).mp hz)).2]
    norm_num
  exact (not_le.mpr (show (0 : ℤ) < 1 by decide)) (one.symm.trans_le bad)

theorem obstruction {I : Type*} [Fintype I] (F : (Option I → ℝ) → (Option I → ℝ))
    (c : Continuous F) (bound : ∃ B : ℝ, ∀ z i, |F z i| ≤ B)
    (localform : ∀ z, F z = z → ∀ᶠ y in 𝓝 z,
      F y none = 2 * y none - z none ∧ ∀ i, F y (some i) = 0) : False := by
  apply obstruction_at F c bound
  intro z hz
  refine ⟨none,?_⟩
  filter_upwards [localform z hz] with y hy
  refine ⟨hy.1,?_⟩
  rintro (_|i) ne
  · exact (ne rfl).elim
  rw [hy.2 i,← hz]
  exact ((localform z hz).self_of_nhds.2 i).symm

end MarkovEquilibrium.Revision.Central.Index
