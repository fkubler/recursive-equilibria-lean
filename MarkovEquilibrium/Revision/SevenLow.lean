import MarkovEquilibrium.Revision.SevenLevels

/-! Step 6. A low short return implies an impossible jump in W. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Game.System
open Set
set_option maxHeartbeats 1500000
variable {r : System} {Γ : ℝ → ℝ} {peak : ℝ} (g : Geometry r.z Γ peak)
include g

lemma left_mono {x y} (hx : lo ≤ x) (hy : y ≤ peak) (he : x ≤ y) : Γ x ≤ Γ y :=
  g.inc.monotoneOn ⟨hx,he.trans hy⟩ ⟨hx.trans he,hy⟩ he

lemma right_mono {x y} (hx : peak ≤ x) (hy : y ≤ top) (he : x ≤ y) : Γ y ≤ Γ x :=
  g.dec.antitoneOn ⟨hx,he.trans hy⟩ ⟨hx.trans he,hy⟩ he

lemma Qmono {x y} (hx : lo ≤ x) (hy : y ≤ 6) (he : x ≤ y) : Q x ≤ Q y :=
  g.Qmono.monotoneOn ⟨hx,he.trans hy⟩ ⟨hx.trans he,hy⟩ he

lemma target_lo {x} (hx : r.Target x) : lo ≤ x := (target_range g hx).1
lemma target_six {x} (hx : r.Target x) : x ≤ 6 := (r.range _ hx.1).2

lemma large {x} (hx : r.Target x) (hp : peak ≤ x) (hv : r.W r.star ≤ 6.187) :
    6.439 < r.W x := by
  have h : 1.2 < x := by
    by_contra! h
    have he := right_mono g hp (by norm_num [top]) h
    linarith only [he,level g hx ((ell_le g).le.trans hp),g.g120.1,hv]
  exact g.q120.1.trans_le ((Qmono g (by norm_num [lo]) (target_six g hx) h.le).trans (W_ge g hx.1))

lemma kept_low {x} (hx : r.Target x) (hl : x < ell) (h : ¬ r.Falls x) : r.y x = x := by
  rw [Falls,min_eq_left hl.le] at h
  exact le_antisymm (r.down _ hx.1) (le_of_not_gt h)

lemma star_kept (hl : r.star < ell) (hf : ¬ r.Falls r.star) : r.W r.star < Γ r.star := by
  have he := kept_low g (starT g) hl hf
  have h := star_info g
  have hh := target_H g h.1
  rw [he] at hh
  have hy := r.yrange _ r.long
  have hi : ell ≤ r.next r.a7 := (show ell ≤ 99/100 by norm_num [ell]).trans
    (r.ba.1.trans r.long_up)
  rw [r.forget _ r.long hi] at hy
  rw [← h.2.1,← hh]
  exact g.Hmono ⟨hy.1,hy.2.le⟩ ⟨target_lo g h.1,hl.le⟩ h.2.2

lemma star_forced (hl : r.star < ell) (hv : Γ ell ≤ r.W r.star) : r.Falls r.star := by
  by_contra hf
  exact not_lt_of_ge ((left_mono g (target_lo g (starT g)) (ell_le g).le hl.le).trans hv)
    (star_kept g hl hf)

/-- Step 6a. The short return or its immediate repeat supplies a low
target at which the ratio falls at the next b. -/
lemma low_exists (hl : r.star < ell) : ∃ x, r.Target x ∧ x < ell ∧ r.Falls x := by
  have hs := starT g
  by_cases hf : r.Falls r.star
  · exact ⟨_,hs,hl,hf⟩
  have hy := kept_low g hs hl hf
  have ht := repeat_target hs
  have hu := short_rise g hs.1
  rw [hy] at hu
  refine ⟨_,ht,?_,follow_falls g hs ht hl (hy.trans_lt hu)⟩
  by_contra! h
  have hv := star_kept g hl hf
  have hm := level g ht h
  have hp : peak ≤ r.next r.star := by
    by_contra! hp
    exact not_lt_of_ge (left_mono g (target_lo g hs) hp.le hu.le) (hm.trans_lt hv)
  obtain ⟨hg,hq⟩ := low_G g ⟨target_lo g hs,hl.le⟩
  have hb := large g ht hp (by linarith only [hv,hq])
  linarith only [hb,hv,hq,W_next hs.1,(low_Q g ⟨target_lo g hs,hl.le⟩).1]

lemma low_witness (hl : r.star < ell) :
    ∃ u, r.Target u ∧ r.Falls u ∧ 6.1668 < r.W u ∧ r.W u < 6.1673 := by
  obtain ⟨t,ht,hu,hf⟩ := low_exists g hl
  have he := short_target g ht.1
  refine ⟨_,he,follow_falls g ht he hu (short_rise g ht.1),?_⟩
  rw [← r.b_zero _ ht.1 hf,target_H g ht]
  exact low_G g ⟨target_lo g ht,hu.le⟩

lemma middle_impossible (hl : r.star < ell) {u} (hu : r.Target u)
    (hw : 6.1668 < r.W u) (hw' : r.W u < 6.1673) (he : ell ≤ u) : False := by
  have hu' : u < 0.97 := by
    by_contra! h
    linarith only [g.q97,Qmono g (by norm_num [lo]) (target_six g hu) h,W_ge g hu.1,hw']
  have hv : r.W r.star < 6.187 := by
    rw [← level g hu he]
    exact (left_mono g (target_lo g hu) (by linarith [g.peak_range.1]) hu'.le).trans_lt g.g97
  have hfix : r.next u = u := by
    apply Eq.symm
    apply (r.repeat_up _ hu.1).eq_or_lt.resolve_right
    intro hy
    have hp := (no_upper_next g hu (repeat_target hu) he hy).2
    have hb := large g (repeat_target hu) hp.le hv.le
    have hq := g.qLo.trans_le (Qmono g le_rfl (target_six g hu) (target_lo g hu))
    linarith only [hb,hq,hw',W_next hu.1]
  have hval := fixed_W hu.1 (upper_falls hu.1 he) hfix
  have hu0 : 0.96 < u := by
    by_contra! h
    linarith only [g.q96,hw,hval,Qmono g (target_lo g hu) (by norm_num) h]
  have hv0 : 6.181 < r.W r.star := by
    rw [← level g hu he]
    exact g.g96.trans_le (left_mono g (by norm_num [lo])
      (by linarith [g.peak_range.1]) hu0.le)
  have hs := starT g
  have hf := star_forced g hl (by linarith only [g.gEll.2,hv0])
  have hj := (jump g hs hl hf (by linarith only [hv0])).2
  have ht := repeat_target hs
  obtain ⟨h₁,h₂⟩ := low_Q g ⟨target_lo g hs,hl.le⟩
  have hb : 6.34 < r.W (r.next r.star) ∧ r.W (r.next r.star) < 6.38 :=
    by constructor <;> linarith only [hj,h₁,h₂,hv,hv0]
  rcases lt_or_ge (r.next r.star) ell with ht'|ht'
  · linarith only [hb.1,low_cap g ht ht' (next_falls g hs hf)]
  rcases lt_or_ge (r.next r.star) peak with hp|hp
  · have ht0 : r.next r.star = u :=
      g.inc.injOn ⟨target_lo g ht,hp.le⟩
        ⟨target_lo g hu,by linarith [g.peak_range.1]⟩
        ((level g ht ht').trans (level g hu he).symm)
    rw [ht0] at hb
    linarith only [hb.1,hw']
  linarith only [hb.2,large g ht hp hv.le]

lemma cap_of_level {t} (hp : peak ≤ t) (hh : Γ t < r.W r.star) (hu : t ≤ 6) :
    ∀ x, r.Target x → Q x ≤ Q t := by
  intro x hx
  apply Qmono g (target_lo g hx) hu
  by_contra! he
  have hm := right_mono g hp (target_range g hx).2 he.le
  rw [level g hx (((ell_le g).le.trans hp).trans he.le)] at hm
  exact not_lt_of_ge hm hh

end MarkovEquilibrium.Revision.Seven.Game.System
