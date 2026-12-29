import MarkovEquilibrium.Revision.SharpBand
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots
open Filter Set Topology
set_option maxHeartbeats 2400000


variable {γ ι : ℝ}

lemma psi_below {x : ℝ} (hx : 0 < x) : ψ γ x < x := by
  have hp := Real.rpow_pos_of_pos hx (γ-1)
  rw [ψ]
  apply mul_lt_of_lt_one_right hx
  exact (div_lt_one (by positivity : 0 < 1+x^(γ-1))).mpr (by linarith)

lemma psi_p {x : ℝ} (hx : 0 < x) : 0 < ψ γ x := by
  unfold ψ φ
  positivity

lemma psi_inc (hg : 2 < γ) {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    ψ γ x < ψ γ y := by
  have hp := hx.trans hy
  have e := Real.rpow_lt_rpow hx.le hy (by linarith : 0 < γ - 1)
  unfold ψ φ
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hy (by positivity))
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem Cusp.near (q : Cusp γ ι) {l u : ℝ} (hl : 0 < l) (hlc : l < q.c) (hcu : q.c < u) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < q.D e ∧ 0 < q.T e ∧ ι < q.D e/(1+q.D e) ∧
      γ*q.T e*q.c < 1 ∧ ∃ a b, l < a ∧ b < u ∧ ψ γ b < q.c ∧
        Band γ (q.D e) (q.T e) q.K a q.c b := by
  have hg := q.risk
  have hp := q.cp
  have hψ : ContinuousAt (ψ γ) q.c := by
    unfold ψ φ
    fun_prop (disch := first | positivity | exact Or.inl hp.ne')
  obtain ⟨v,hv,hcv,hv'⟩ := ((show ∀ᶠ v in 𝓝[>] q.c, v < u from
    (gt_mem_nhds hcu).filter_mono nhdsWithin_le_nhds).and
    ((show ∀ᶠ v in 𝓝[>] q.c, q.c < v from self_mem_nhdsWithin).and
    ((hψ.eventually (gt_mem_nhds (psi_below hp))).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨hL,hR⟩ := q.outside hl hlc hcv
  have hd : Tendsto q.D (𝓝 0) (𝓝 q.d) := by simpa using q.cont_D.tendsto 0
  have ht : Tendsto q.T (𝓝 0) (𝓝 q.t) := by simpa using q.cont_T.tendsto 0
  have hs := hd.div (tendsto_const_nhds.add hd) (show 1+q.d ≠ 0 by linarith [q.dp])
  have hsm := (ht.const_mul γ).mul_const q.c
  have small : γ*q.t*q.c < 1 := by linarith [q.small]


  filter_upwards [self_mem_nhdsWithin,
    (hd.eventually (lt_mem_nhds q.dp)).filter_mono nhdsWithin_le_nhds,
    (ht.eventually (lt_mem_nhds q.tp)).filter_mono nhdsWithin_le_nhds,
    (hs.eventually (lt_mem_nhds q.share)).filter_mono nhdsWithin_le_nhds,
    (hsm.eventually (gt_mem_nhds small)).filter_mono nhdsWithin_le_nhds,
    ((q.res_lim l).eventually (gt_mem_nhds hL)).filter_mono nhdsWithin_le_nhds,
    ((q.res_lim v).eventually (lt_mem_nhds hR)).filter_mono nhdsWithin_le_nhds]
    with e he hd' ht' hs' hr rl rv
  have hn := q.middle_negative (show 0 < e from he)
  obtain ⟨a,b,ha,ha',hb',ea,eb⟩ := bracket hg hd' ht' q.kp hp (q.middle_zero e) hn
  have band := band_of_signs hg hd' ht' q.kp ha ha' hb' ea (q.middle_zero e) eb hn
  have hal : l < a := by
    rcases lt_trichotomy a l with h|h|h
    · exact (not_le.mpr (band.before l h hlc) (le_of_lt rl)).elim
    · subst a; exact (ne_of_lt rl ea).elim
    · exact h
  have hbv : b < v := by
    rcases lt_trichotomy v b with h|h|h
    · exact (not_le.mpr (band.after v hcv h) (le_of_lt rv)).elim
    · subst b; exact ((ne_of_gt rv) eb).elim
    · exact h
  exact ⟨hd',ht',hs',hr,a,b,hal,hbv.trans hv,(psi_inc hg (hp.trans hb') hbv).trans hv',band⟩

end MarkovEquilibrium.Revision.ThreeRoots
