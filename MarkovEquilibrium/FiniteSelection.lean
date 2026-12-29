import Mathlib

/-!
# A continuous selection of finitely many monotone branches

This lemma handles all branch changes at once. There is no assumption that a
path admits a finite partition into intervals with a fixed active branch.
-/

noncomputable section
open Filter Topology

namespace MarkovEquilibrium
namespace FiniteSelection

/-- Close to a point, every selected continuous branch must be one of the
branches that agrees with the selection at that point. -/
theorem eventually_active_branch {I : Type*} [Finite I]
    {s : Set ℝ} {f : ℝ → ℝ} {g : I → ℝ → ℝ} {x : ℝ}
    (hf : ContinuousWithinAt f s x)
    (hg : ∀ i, ContinuousWithinAt (g i) s x) :
    ∀ᶠ y in 𝓝[s] x, ∀ i, f y = g i y → f x = g i x := by
  classical
  rw [Filter.eventually_all]
  intro i
  by_cases heq : f x = g i x
  · exact Filter.Eventually.of_forall (fun _ _ => heq)
  · have hne : f x - g i x ≠ 0 := sub_ne_zero.mpr heq
    filter_upwards [((hf.sub (hg i)).tendsto.eventually_ne hne)] with y hy
    intro hyEq
    exact False.elim (hy (sub_eq_zero.mpr hyEq))

/-- A continuous scalar selection of finitely many continuous nondecreasing
branches is nondecreasing on the interval. The proof uses a maximum of a
slightly tilted selection, so it also permits infinitely many branch changes. -/
theorem monotoneOn_of_finite_selection {I : Type*} [Finite I]
    {a b : ℝ} {f : ℝ → ℝ} {g : I → ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hg : ∀ i, ContinuousOn (g i) (Set.Icc a b))
    (hmono : ∀ i, MonotoneOn (g i) (Set.Icc a b))
    (hselect : ∀ t ∈ Set.Icc a b, ∃ i, f t = g i t) :
    MonotoneOn f (Set.Icc a b) := by
  classical
  intro x hx y hy hxy
  by_contra hnot
  have hdrop : f y < f x := lt_of_not_ge hnot
  have hxy' : x < y := lt_of_le_of_ne hxy (by
    intro heq
    subst y
    exact (lt_irrefl _ hdrop))
  let ε : ℝ := (f x - f y) / (2 * (y - x))
  have hε : 0 < ε := div_pos (sub_pos.mpr hdrop) (by linarith)
  have hεmul : ε * (y - x) = (f x - f y) / 2 := by
    dsimp [ε]
    field_simp [ne_of_gt (sub_pos.mpr hxy')]
    <;> ring
  let F : ℝ → ℝ := fun t => f t + ε * t
  have hFxy : F y < F x := by
    dsimp [F]
    nlinarith [hεmul]
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  have hF : ContinuousOn F (Set.Icc x y) :=
    (hf.mono hsub).add ((continuous_const.mul continuous_id).continuousOn)
  obtain ⟨z, hz, hmax⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc x y)).exists_isMaxOn ⟨x, le_rfl, hxy⟩ hF
  have hzab := hsub hz
  have hzy : z < y := lt_of_le_of_ne hz.2 (by
    intro heq
    have hzx := hmax (show x ∈ Set.Icc x y from ⟨le_rfl, hxy⟩)
    rw [heq] at hzx
    exact (not_le_of_gt hFxy) hzx)
  have hactive := eventually_active_branch (hf z hzab) (fun i => hg i z hzab)
  obtain ⟨δ, hδ, hδactive⟩ := Metric.mem_nhdsWithin_iff.mp hactive
  let d : ℝ := min (δ / 2) ((y - z) / 2)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hdδ : d < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdy : d ≤ y - z := (min_le_right _ _).trans (by linarith)
  let w : ℝ := z + d
  have hzw : z < w := by dsimp [w]; linarith
  have hwy : w ≤ y := by dsimp [w]; linarith
  have hwxy : w ∈ Set.Icc x y := ⟨hz.1.trans hzw.le, hwy⟩
  have hwab := hsub hwxy
  have hwnear : w ∈ Metric.ball z δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hzw)]
    dsimp [w]
    linarith
  obtain ⟨i, hi⟩ := hselect w hwab
  have hiz : f z = g i z := hδactive ⟨hwnear, hwab⟩ i hi
  have hfw : f z ≤ f w := by
    rw [hiz, hi]
    exact hmono i hzab hwab hzw.le
  have hFzw : F z < F w := by
    dsimp [F]
    nlinarith [mul_pos hε (sub_pos.mpr hzw)]
  exact (not_le_of_gt hFzw) (hmax hwxy)

end FiniteSelection
end MarkovEquilibrium
