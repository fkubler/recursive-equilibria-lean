import MarkovEquilibrium.Revision.CentralInterval
import MarkovEquilibrium.FixedPoint.brouwer
/-! A continuous correction map in the endpoint box. We apply (106)
directly to the projected intervals [A,B]. On the central interval
these clamps agree with the original guesses, hence the recursions
have the same solution. -/
noncomputable section
open Set Real Classical
open scoped NNReal
namespace MarkovEquilibrium.Revision.Central
open Sweep TwoAcyclic
variable {S : Type*} [Fintype S] {p : Problem S}

/-- Joint continuity in the guesses and the current ratio in (106). -/
theorem clipped {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (q : Kernel S) (A B : Z → S → ℝ) (a : ∀ i, Continuous (fun z => A z i))
    (b : ∀ i, Continuous (fun z => B z i)) {l u : ℝ}
    (bounds : ∀ z i, l ≤ A z i ∧ A z i ≤ B z i ∧ B z i ≤ u)
    (g : S → ℝ → ℝ) (cg : ∀ s, Continuous (g s)) :
    ∃ V : Z → S → ℝ → ℝ, (∀ i, Continuous (fun z : Z × ℝ => V z.1 i z.2)) ∧
      ∀ z i k, V z i k = g i k + q.Q i (fun j => max 0 (V z j (clamp (A z j) (B z j) k))) := by
  let I := ↥(Icc l u)
  let m : S → Z × ℝ → I := fun j z => ⟨clamp (A z.1 j) (B z.1 j) z.2, by
    have h := bounds z.1 j
    have hh := clamp_mem h.2.1 z.2
    exact ⟨h.1.trans hh.1,hh.2.trans h.2.2⟩⟩
  have cm : ∀ j, Continuous (m j) := fun j =>
    ((a j |>.comp continuous_fst).max (((b j).comp continuous_fst).min continuous_snd)).subtype_mk _
  let R := fun (X : S → C(Z × I,ℝ)) (i : S) (z : Z × ℝ) =>
    g i z.2 + q.Q i (fun j => max 0 (X j (z.1,m j z)))
  have cr (X : S → C(Z × I,ℝ)) (i : S) : Continuous (R X i) :=
    ((cg i).comp continuous_snd).add (continuous_const.mul (continuous_finset_sum _ fun j _ =>
      continuous_const.mul (continuous_const.max ((X j).continuous.comp
        (continuous_fst.prodMk (cm j))))))
  let F : (S → C(Z × I,ℝ)) → (S → C(Z × I,ℝ)) := fun X i =>
    ⟨fun z => R X i (z.1,z.2.val), (cr X i).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  let d : ℝ≥0 := ⟨q.β,q.pos.le⟩
  have con : ContractingWith d F := by
    refine ⟨q.lt,LipschitzWith.of_dist_le_mul ?_⟩
    intro X Y
    change dist (F X) (F Y) ≤ q.β * dist X Y
    apply (dist_pi_le_iff (mul_nonneg q.pos.le dist_nonneg)).mpr
    intro i
    apply (ContinuousMap.dist_le (mul_nonneg q.pos.le dist_nonneg)).mpr
    intro z
    change dist (R X i (z.1,z.2.val)) (R Y i (z.1,z.2.val)) ≤ _
    unfold R
    rw [dist_add_left]
    apply q.distance i dist_nonneg
    intro j
    have aux (x y : ℝ) : dist (max 0 x) (max 0 y) ≤ dist x y := by
      rw [Real.dist_eq,Real.dist_eq,abs_sub_le_iff]
      constructor
      · rw [sub_le_iff_le_add]
        exact max_le (add_nonneg (abs_nonneg _) (le_max_left _ _))
          (by linarith only [le_abs_self (x-y),le_max_right (0:ℝ) y])
      · rw [sub_le_iff_le_add]
        exact max_le (add_nonneg (abs_nonneg _) (le_max_left _ _))
          (by linarith only [neg_le_abs (x-y),le_max_right (0:ℝ) x])
    exact (aux _ _).trans ((ContinuousMap.dist_apply_le_dist _).trans (dist_le_pi_dist X Y j))
  let X := con.fixedPoint F
  have fix : F X = X := con.fixedPoint_isFixedPt
  refine ⟨fun z i k => R X i (z,k),cr X,fun z i k => ?_⟩
  have ht (j : S) : R X j (z,clamp (A z j) (B z j) k) = X j (z,m j (z,k)) :=
    congrArg (fun V : S → C(Z × I,ℝ) => V j (z,m j (z,k))) fix
  simp_rw [ht]
  rfl

end MarkovEquilibrium.Revision.Central
