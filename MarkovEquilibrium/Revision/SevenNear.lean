import MarkovEquilibrium.Revision.SevenLow

/-! Steps 6d and 7. The low-target alternative is impossible, and
the short return ends at a fixed point close to one. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Game.System
open Set
set_option maxHeartbeats 1500000
variable {r : System} {Γ : ℝ → ℝ} {peak : ℝ} (g : Geometry r.z Γ peak)
include g

lemma small_impossible (hl : r.star < ell) {u} (hu : r.Target u) (hf : r.Falls u)
    (hw : 6.1668 < r.W u) (hw' : r.W u < 6.1673) (he : u < ell) : False := by
  have hx := repeat_target hu
  have hj := (jump g hu he hf (by linarith only [hw])).2
  obtain ⟨h₁,h₂⟩ := low_Q g ⟨target_lo g hu,he.le⟩
  have hb : 6.284 < r.W (r.next u) ∧ r.W (r.next u) < 6.291 :=
    by constructor <;> linarith only [hj,h₁,h₂,hw,hw']
  have hxe : ell ≤ r.next u := by
    by_contra! h
    linarith only [hb.1,low_cap g hx h (next_falls g hu hf)]
  have hxp : r.next u < peak := by
    by_contra! h
    have hm := Qmono g (by norm_num [lo] : lo ≤ 1.09) (target_six g hx)
      (by linarith only [h,g.peak_range.1])
    linarith only [hb.2,g.q109,hm,W_ge g hx.1]
  have hv : Γ ell ≤ r.W r.star := by
    rw [← level g hx hxe]
    exact left_mono g lo_ell.le hxp.le hxe
  have hs := starT g
  have hsf := star_forced g hl hv
  have hxF := upper_falls hx.1 hxe
  have hr := repeat_formula hx.1 hxF
  rcases le_or_gt (r.next u) 0.99 with hx'|hx'
  · have hc := cap_of_level g (t := 1.24) (by linarith [g.peak_range.2])
      (by linarith only [g.g124,hv,g.gEll.1]) (by norm_num)
    have hm := target_cap g hc (repeat_target hx) (next_falls g hx hxF)
    have hq := Qmono g (target_lo g hx) (by norm_num) hx'
    linarith only [hb.1,hr,hm,hq,g.q99,g.q124]
  have hv' : 6.195 < r.W r.star := by
    rw [← level g hx hxe]
    exact g.g99.trans_le (left_mono g (by norm_num [lo]) hxp.le hx'.le)
  have hc := cap_of_level g (t := 1.2) (by linarith [g.peak_range.2])
    (g.g120.2.trans hv') (by norm_num)
  have hm := target_cap g hc (repeat_target hs) (next_falls g hs hsf)
  have hvs : r.W r.star < 6.206 := by
    linarith only [hm,repeat_formula hs.1 hsf,g.q120.2,(low_Q g ⟨target_lo g hs,hl.le⟩).2]
  have hsx : r.next u < 1.02 := by
    by_contra! h
    have hg := left_mono g (by norm_num [lo]) hxp.le h
    linarith only [hg,hvs,g.g102,level g hx hxe]
  have hm' := target_cap g hc (repeat_target hx) (next_falls g hx hxF)
  have hq := Qmono g (target_lo g hx) (by norm_num) hsx.le
  linarith only [hb.1,hr,hm',hq,g.q102,g.q120.2]

/-- Step 6. -/
lemma star_lower : ell ≤ r.star := by
  by_contra! h
  obtain ⟨u,hu,hf,hw,hw'⟩ := low_witness g h
  rcases lt_or_ge u ell with he|he
  · exact small_impossible g h hu hf hw hw' he
  exact middle_impossible g h hu hw hw' he


lemma star_level : Γ r.star = r.W r.star := level g (starT g) (star_lower g)
lemma star_range : r.star ∈ Icc ell top := ⟨star_lower g,(target_range g (starT g)).2⟩

lemma star_high : r.star < 1.01 := by
  by_contra! h
  have hm := g.gap.antitoneOn ⟨by norm_num [ell],by norm_num [top]⟩ (star_range g) h
  linarith only [g.g101,g.q101.1,star_level g,W_ge g (starT g).1,hm]

lemma star_fixed : r.next r.star = r.star := by
  have hs := starT g
  apply Eq.symm
  apply (r.repeat_up _ hs.1).eq_or_lt.resolve_right
  intro h
  have hx := repeat_target hs
  have hp := (no_upper_next g hs hx (star_lower g) h).2
  have hg := level g hx ((star_lower g).trans h.le)
  have hs' := star_high g
  have hv : Γ r.star < 6.205 :=
    (left_mono g (target_lo g hs) (by linarith [g.peak_range.1]) hs'.le).trans_lt g.g101
  have hu : 1.17 < r.next r.star := by
    by_contra! he
    have ht := right_mono g hp.le (by norm_num [top]) he
    linarith only [g.g117,ht,hg,hv,star_level g]
  have hm := g.gap.antitoneOn ⟨le_rfl,ell_top.le⟩ (star_range g) (star_lower g)
  have hq := Qmono g (target_lo g hs) (by norm_num) hs'.le
  have hq' := Qmono g (by norm_num [lo]) (target_six g hx) hu.le
  have hl := (low_Q g ⟨lo_ell.le,le_rfl⟩).1
  linarith only [W_next hs.1,W_ge g hx.1,star_level g,hm,hq,hq',g.q117,g.q101.2,hl,g.gEll.2]

lemma star_eq : Γ r.star = Q r.star :=
  (star_level g).trans (fixed_W (starT g).1 (upper_falls (starT g).1 (star_lower g)) (star_fixed g))

lemma star_low : 0.99 < r.star := by
  by_contra! h
  have hm := g.gap.antitoneOn (star_range g) ⟨by norm_num [ell],by norm_num [top]⟩ h
  linarith only [star_eq g,hm,g.g99,g.q99]

lemma star_below : r.star < 1 ↔ r.z < 0.7 := by
  have hm := g.gap.lt_iff_lt (a := (1:ℝ)) ⟨by norm_num [ell],by norm_num [top]⟩ (star_range g)
  rw [← g.ref_lo]
  rw [star_eq g,sub_self,sub_neg] at hm
  exact hm.symm

lemma star_above : 1 < r.star ↔ 0.7 < r.z := by
  have hm := g.gap.lt_iff_lt (b := (1:ℝ)) (star_range g) ⟨by norm_num [ell],by norm_num [top]⟩
  rw [← g.ref_hi]
  rw [star_eq g,sub_self,sub_pos] at hm
  exact hm.symm

end MarkovEquilibrium.Revision.Seven.Game.System
