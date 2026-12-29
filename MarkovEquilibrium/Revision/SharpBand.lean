import MarkovEquilibrium.Revision.SharpCusp
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots
open Filter Set Topology
set_option maxHeartbeats 2400000


structure Band (γ d t K a c b : ℝ) : Prop where
  ap : 0 < a
  ac : a < c
  cb : c < b
  ra : residual γ d t K a = 0
  rc : residual γ d t K c = 0
  rb : residual γ d t K b = 0
  da : first γ d t K a ≠ 0
  db : first γ d t K b ≠ 0
  left : ∀ y, 0 < y → y < a → residual γ d t K y < 0
  right : ∀ y, b < y → 0 < residual γ d t K y
  before : ∀ y, a < y → y < c → 0 < residual γ d t K y
  after : ∀ y, c < y → y < b → residual γ d t K y < 0

variable {γ d t K a b c ι : ℝ}

lemma band_of_signs (hg : 2 < γ) (hd : 0 < d) (ht : 0 < t) (hk : 0 < K)
    (ha : 0 < a) (hac : a < c) (hcb : c < b)
    (ea : residual γ d t K a = 0) (ec : residual γ d t K c = 0) (eb : residual γ d t K b = 0)
    (hn : first γ d t K c < 0) : Band γ d t K a c b := by
  let r := residual γ d t K
  have h₁ : 0 ≤ γ := by linarith
  have h₂ : 0 ≤ γ-1 := by linarith
  have hc := ha.trans hac
  have hcont : Continuous r := by
    unfold r residual
    fun_prop (disch := first | exact Or.inr h₁ | exact Or.inr h₂ | positivity)
  have inter {x y : ℝ} (hl : x ≤ y) (e : r x ≤ 0) (f : 0 ≤ r y) :
      ∃ z ∈ Icc x y, r z = 0 :=
    intermediate_value_Icc hl hcont.continuousOn (show (0:ℝ) ∈ Icc (r x) (r y) from ⟨e,f⟩)
  have hneg : ∀ᶠ x in 𝓝[≠] c, slope r c x < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp (derivative γ d t K hc)).eventually (gt_mem_nhds hn)
  have step {x y : ℝ} (hx : x < c) (hy : c < y) :
      (∃ z ∈ Ioo x c, 0 < r z) ∧ (∃ z ∈ Ioo c y, r z < 0) := by
    obtain ⟨u,hu,hu',su⟩ := ((show ∀ᶠ u in 𝓝[<] c, x < u from
      (lt_mem_nhds hx).filter_mono nhdsWithin_le_nhds).and
      ((show ∀ᶠ u in 𝓝[<] c, u < c from self_mem_nhdsWithin).and
        (hneg.filter_mono (nhdsLT_le_nhdsNE c)))).exists
    obtain ⟨v,hv,hv',sv⟩ := ((show ∀ᶠ v in 𝓝[>] c, v < y from
      (gt_mem_nhds hy).filter_mono nhdsWithin_le_nhds).and
      ((show ∀ᶠ v in 𝓝[>] c, c < v from self_mem_nhdsWithin).and
        (hneg.filter_mono (nhdsGT_le_nhdsNE c)))).exists
    have e : r c = 0 := ec
    rw [slope_def_field,e,sub_zero,div_lt_iff_of_neg (sub_neg.mpr hu'),zero_mul] at su
    rw [slope_def_field,e,sub_zero,div_lt_iff₀ (sub_pos.mpr hv'),zero_mul] at sv
    exact ⟨⟨u,⟨hu,hu'⟩,su⟩,⟨v,⟨hv',hv⟩,sv⟩⟩


  obtain ⟨u,hu,eu⟩ := critical ha hac ea ec
  obtain ⟨v,hv,ev⟩ := critical hc hcb ec eb
  refine ⟨ha,hac,hcb,ea,ec,eb,?_,?_,?_,?_,?_,?_⟩
  · exact fun e => no_three_critical hg hd ht hk ha hu.1 (hu.2.trans hv.1) e eu ev
  · exact fun e => no_three_critical hg hd ht hk (ha.trans hu.1) (hu.2.trans hv.1) hv.2 eu ev e
  · intro y hy hya
    by_contra! he
    have h0 : r 0 < 0 := by
      simp only [r,residual,Real.zero_rpow (by linarith : γ ≠ 0),
        Real.zero_rpow (by linarith : γ-1 ≠ 0)]
      linarith
    obtain ⟨w,hw,ew⟩ := inter hy.le h0.le he
    have hw0 := lt_of_le_of_ne hw.1 (fun h => h0.ne (h.symm ▸ ew))
    exact no_four hg hd ht hk hw0 (hw.2.trans_lt hya) hac hcb ew ea ec eb
  · intro y hy
    by_contra! he
    let w := y + K/d + 1
    have hw : y < w := by unfold w; linarith [div_pos hk hd]
    have hp : 0 < r w := by
      have hw' := ((hc.trans hcb).trans hy).trans hw
      have huw := Real.rpow_pos_of_pos hw' (γ-1)
      have hdu : K < w*d := (div_lt_iff₀ hd).mp (by unfold w; linarith)
      rw [show r = residual γ d t K from rfl,form hw']
      nlinarith only [hdu,hw',mul_pos (sub_pos.mpr hdu) huw,
        mul_pos (mul_pos hk ht) (mul_pos hw' huw)]
    obtain ⟨z,hz,ez⟩ := inter hw.le he hp.le
    exact no_four hg hd ht hk ha hac hcb (hy.trans_le hz.1) ea ec eb ez
  · intro y hy h
    by_contra! he
    obtain ⟨w,hw,ew⟩ := (step h hcb).1
    obtain ⟨z,hz,ez⟩ := inter hw.1.le he ew.le
    exact no_four hg hd ht hk ha (hy.trans_le hz.1) (hz.2.trans_lt hw.2) hcb ea ez ec eb
  · intro y hy h
    by_contra! he
    obtain ⟨w,hw,ew⟩ := (step hac hy).2
    obtain ⟨z,hz,ez⟩ := inter hw.2.le ew.le he
    exact no_four hg hd ht hk ha hac (hw.1.trans_le hz.1) (hz.2.trans_lt h) ea ec ez eb

end MarkovEquilibrium.Revision.ThreeRoots
