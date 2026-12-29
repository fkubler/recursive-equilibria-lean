import MarkovEquilibrium.Revision.SharpBounds
/-! Appendix B.4, Step 5. Closedness and compactness at the singular
limit of the calibrated branch. -/
noncomputable section
open Set Real Classical Filter
open scoped Topology
namespace MarkovEquilibrium.Revision.ThreeRoots.Setup
open Model Branch
set_option maxHeartbeats 2200000
variable {γ ι : ℝ} (q : Setup γ ι)

def zmax (η : ℝ) (i : Bool) (h : I) := (q.Ω+2)*q.U/q.R η 0 i h 2
lemma R_end {η : ℝ} (hη : 0 < η) (i : Bool) (h : I) : 0 < q.R η 0 i h 2 := by
  fin_cases h
  · exact mul_pos q.θp q.pos
  · exact hη
  · exact mul_pos q.theta q.pos

lemma R_some {η : ℝ} (hη : 0 < η) (i : Bool) (t : I) : ∃ h, 0 < q.R η 0 i h t := by
  fin_cases t
  · exact ⟨1,q.J_pos i⟩
  · exact ⟨1,hη⟩
  · exact ⟨1,hη⟩

variable {q} {η ε : ℝ} {i : Bool} {x : Triple} {z : Plan}

lemma Solution.z_upper (s : q.Solution η ε i x z) (hη : 0 < η) (sm : q.Small η)
    (hε : ε ∈ Icc (0:ℝ) 1) (h t : I) : z h t ≤ q.zmax η i h := by
  have hm : z h t ≤ z h 2 := by
    have m₁ : z h 0 ≤ z h 1 := s.mono h 1
    have m₂ : z h 1 ≤ z h 2 := s.mono h 2
    fin_cases t
    · exact m₁.trans m₂
    · exact m₂
    · exact le_rfl
  apply hm.trans
  rw [zmax,le_div_iff₀ (q.R_end hη _ _),mul_comm]
  exact (s.price_lower hη.le hε.1 h 2).trans (mul_le_mul
    (show q.resources ε i 2 ≤ q.Ω+2 by change q.Ω+2*ε ≤ _; linarith [hε.2])
    (s.price_upper ⟨hη.le,sm.1⟩ hε 2) (s.xp 2).le (by linarith [q.pos]))

variable {E : ℕ → ℝ} {X : ℕ → Triple} {Z : ℕ → Plan}

lemma cons_tendsto (he : Tendsto E atTop (𝓝 0))
    (hx : Tendsto X atTop (𝓝 x)) (hz : Tendsto Z atTop (𝓝 z))
    (px : ∀ t, 0 < x t) (h t : I) :
    Tendsto (fun n => q.cons η (E n) i (X n) (Z n) h t) atTop
      (𝓝 (q.cons η 0 i x z h t)) :=
  ((((q.cR η i h t).continuousAt.tendsto.comp he).mul
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hz h) t)).div (tendsto_pi_nhds.mp hx t) (px t).ne')

lemma wealth_tendsto (he : Tendsto E atTop (𝓝 0))
    (hx : Tendsto X atTop (𝓝 x)) (hz : Tendsto Z atTop (𝓝 z))
    (px : ∀ t, 0 < x t) (h t : I) :
    Tendsto (fun n => q.wealth η (E n) i (X n) (Z n) h t) atTop
      (𝓝 (q.wealth η 0 i x z h t)) := by
  unfold wealth
  apply tendsto_finset_sum
  intro j _
  by_cases hj : t ≤ j
  · simp only [if_pos hj]
    exact ((tendsto_pi_nhds.mp hx j).rpow_const (Or.inl (px j).ne')).mul
      ((cons_tendsto he hx hz px h j).sub ((q.ce i h j).continuousAt.tendsto.comp he))
  simp only [if_neg hj]
  exact tendsto_const_nhds

lemma closed (s : ∀ n, q.Solution η (E n) i (X n) (Z n))
    (hη : 0 < η) (pe : ∀ n, 0 < E n) (he : Tendsto E atTop (𝓝 0))
    (hx : Tendsto X atTop (𝓝 x)) (hz : Tendsto Z atTop (𝓝 z)) :
    q.Solution η 0 i x z := by
  have xt t := tendsto_pi_nhds.mp hx t
  have zt h t := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hz h) t
  have pt (h t : I) : Tendsto (fun n => prev (Z n) h t) atTop (𝓝 (prev z h t)) := by
    unfold prev
    by_cases e : t = 0
    · simp only [if_pos e]; exact tendsto_const_nhds
    simp only [if_neg e]
    exact zt _ _
  have zp (h t : I) : 1 ≤ z h t := ge_of_tendsto (zt h t)
    (Eventually.of_forall fun n => (s n).zp h t)
  have xp (t : I) : 0 < x t := by
    obtain ⟨h,hh⟩ := q.R_some hη i t
    have hb := le_of_tendsto_of_tendsto
      (((q.cR η i h t).continuousAt.tendsto.comp he).mul (zt h t))
      (((q.cω i t).continuousAt.tendsto.comp he).mul (xt t))
      (Eventually.of_forall fun n => (s n).price_lower hη.le (pe n).le h t)
    exact pos_of_mul_pos_right
      ((mul_pos hh (zero_lt_one.trans_le (zp h t))).trans_le hb)
      (q.resources_pos le_rfl i t).le
  refine ⟨xp,zp,fun h t => le_of_tendsto_of_tendsto (pt h t) (zt h t)
    (Eventually.of_forall fun n => (s n).mono h t),fun h t =>
      ge_of_tendsto (wealth_tendsto he hx hz xp h t)
        (Eventually.of_forall fun n => (s n).floor h t),?_,?_⟩
  · intro h t
    exact tendsto_nhds_unique_of_eventuallyEq
      (((zt h t).sub (pt h t)).mul (wealth_tendsto he hx hz xp h t))
      tendsto_const_nhds (Eventually.of_forall fun n => (s n).bind h t)
  · intro t
    exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_finset_sum _ (fun h _ => cons_tendsto he hx hz xp h t))
      ((q.cω i t).continuousAt.tendsto.comp he)
      (Eventually.of_forall fun n => (s n).clear t)

end MarkovEquilibrium.Revision.ThreeRoots.Setup
