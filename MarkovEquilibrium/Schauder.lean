import MarkovEquilibrium.FixedPoint.brouwer

/-! Schauder for a compact convex set. Approximate by a finite simplex
using distance weights, then minimize the displacement on the compact set. -/
noncomputable section
namespace MarkovEquilibrium
open Metric Set
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem approx_schauder (K : Set V) (hn : K.Nonempty) (hc : IsCompact K)
    (hv : Convex ℝ K) (f : K → K) (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ x : K, dist x (f x) ≤ ε := by
  classical
  obtain ⟨t, ht, htfin, hcover⟩ := hc.finite_cover_balls he
  letI := htfin.fintype
  have cover (x : K) : ∃ i : t, dist (x : V) (i : V) < ε := by
    obtain ⟨v, h⟩ := mem_iUnion.mp (hcover x.property)
    obtain ⟨hv, hd⟩ := mem_iUnion.mp h
    exact ⟨⟨v,hv⟩, hd⟩
  let w : K → t → ℝ := fun x i => max 0 (ε - dist (x : V) (i : V))
  have wn (x : K) (i : t) : 0 ≤ w x i := le_max_left _ _
  have wp (x : K) : 0 < ∑ i, w x i := by
    obtain ⟨i,hi⟩ := cover x
    exact Finset.sum_pos' (fun j _ => wn x j)
      ⟨i, Finset.mem_univ _, (sub_pos.mpr hi).trans_le (le_max_right _ _)⟩
  let A : K → stdSimplex ℝ t := fun x =>
    ⟨fun i => w x i / ∑ j, w x j, fun i => div_nonneg (wn x i) (wp x).le,
     by rw [← Finset.sum_div, div_self (wp x).ne']⟩
  let B : stdSimplex ℝ t → K := fun y =>
    ⟨∑ i, y.val i • (i : V), hv.sum_mem (fun i _ => y.property.1 i) y.property.2
      (fun i _ => ht i.property)⟩
  have hA : Continuous A := by
    have cw (i : t) : Continuous fun x => w x i := by unfold w; fun_prop
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (cw i).div
      (continuous_finset_sum _ fun j _ => cw j) (fun x => (wp x).ne')
  have hB : Continuous B := by
    apply Continuous.subtype_mk
    exact continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
  obtain ⟨u,hu⟩ := hn
  obtain ⟨y,hy⟩ := brouwer_fixed_point _ (convex_stdSimplex ℝ t)
    (isCompact_stdSimplex t) ⟨_,(A ⟨u,hu⟩).property⟩
    ⟨fun y => A (f (B y)), hA.comp (hf.comp hB)⟩
  change A (f (B y)) = y at hy
  let x := f (B y)
  refine ⟨B y, ?_⟩
  change dist (↑(B y) : V) (x : V) ≤ ε
  rw [dist_eq_norm, show ↑(B y) - (x : V) = ∑ i, y.val i • ((i : V) - (x : V)) from by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, y.property.2,
          one_smul, B]] -- applied after unfolding distance
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ i, y.val i * ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_of_nonneg (y.property.1 i)]
      by_cases hi : dist (x : V) (i : V) < ε
      · exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm, dist_comm]; exact hi.le)
          (y.property.1 i)
      · have hz : y.val i = 0 := by
          change A x = y at hy
          rw [← hy]
          change w x i / _ = 0
          rw [show w x i = 0 from max_eq_left (sub_nonpos.mpr (le_of_not_gt hi)), zero_div]
        rw [hz, zero_mul, zero_mul]
    _ = ε := by rw [← Finset.sum_mul, y.property.2, one_mul]

theorem schauder (K : Set V) (hn : K.Nonempty) (hc : IsCompact K)
    (hv : Convex ℝ K) (f : K → K) (hf : Continuous f) : ∃ x, f x = x := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  letI : Nonempty K := hn.to_subtype
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_id.dist hf).continuousOn
  refine ⟨a, ?_⟩
  by_contra h
  have hp := dist_pos.mpr (Ne.symm h)
  obtain ⟨b,hb⟩ := approx_schauder K hn hc hv f hf (half_pos hp)
  exact (not_lt_of_ge (show dist a (f a) ≤ dist b (f b) from ha (mem_univ b)))
    (hb.trans_lt (half_lt_self hp))

end MarkovEquilibrium
