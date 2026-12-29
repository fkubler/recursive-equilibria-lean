import MarkovEquilibrium.Revision.SharpInverse
import MarkovEquilibrium.Revision.SharpExcess
/-! Appendix B.4, Step 10. Separation at the middle date. -/
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots.Setup
open Model Branch Filter Topology Real Set
variable {γ ι : ℝ}

lemma different (q : Setup γ ι) (s : Selection q) (k : Bool → Param → ℝ)
    (he : ∀ i, k i 0 = s.y i) (hk : ∀ i, ContDiffAt ℝ 1 (k i) 0) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Btail γ ε (k true (ε,0)) / k true (ε,0) ≠
      Btail γ ε (k false (ε,0)) / k false (ε,0) := by
  have ha : Tendsto (fun ε : ℝ => (ε,(0:Triple))) (𝓝 0) (𝓝 (0:Param)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have ht (i : Bool) : Tendsto (fun ε : ℝ => k i (ε,0)) (𝓝 0) (𝓝 (s.y i)) := by
    rw [← he]
    exact (hk i).continuousAt.tendsto.comp ha
  have hb (i : Bool) : Tendsto (fun ε : ℝ => Btail γ ε (k i (ε,0)) / k i (ε,0))
      (𝓝 0) (𝓝 (φ γ (s.y i))) := by
    have hy := (s.pos i).ne'
    have eq : φ γ (s.y i) = Btail γ 0 (s.y i) / s.y i := by
      rw [φ,Btail,add_zero,← mul_power γ (s.pos i)]
      have hd := (add_pos one_pos (rpow_pos_of_pos (s.pos i) (γ-1))).ne'
      field_simp ; ring
    rw [eq]
    exact (((Bsmooth γ (ε := 0) (s.pos i)).continuousAt.tendsto.comp
      (tendsto_id.prodMk_nhds (ht i))).div (ht i) hy)
  have h : φ γ (s.y false) < φ γ (s.y true) := by
    have hp (i : Bool) := add_pos one_pos (rpow_pos_of_pos (s.pos i) (γ-1))
    rw [φ,φ,div_lt_div_iff₀ (hp _) (hp _)]
    linarith only [rpow_lt_rpow (s.pos false).le s.diff (show 0 < γ-1 by linarith [q.risk])]
  exact (((hb false).eventually_lt (hb true) h).mono fun _ e => e.ne').filter_mono
    nhdsWithin_le_nhds

end MarkovEquilibrium.Revision.ThreeRoots.Setup
