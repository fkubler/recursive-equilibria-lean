import MarkovEquilibrium.Revision.SevenTargets

/-! Step 5. The common short return fixes a level for all upper targets.
For the low targets we use strict increase of the diagonal instead of
introducing a separate name for its zero. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Game.System
open Set
set_option maxHeartbeats 1500000
variable {r : System} {Γ : ℝ → ℝ} {peak : ℝ} (g : Geometry r.z Γ peak)
include g

lemma star_info :
    r.Target r.star ∧ H (r.y ell) = r.W r.star ∧ r.y ell < r.star := by
  have hl : ell ≤ r.next r.a7 :=
    (show ell ≤ 99/100 by norm_num [ell]).trans (r.ba.1.trans r.long_up)
  have he := r.forget _ r.long hl
  unfold star
  rw [← he]
  exact ⟨short_target g r.long,r.b_zero _ r.long (upper_falls r.long hl),short_rise g r.long⟩

lemma starT : r.Target r.star := (star_info g).1

lemma target_range {x} (hx : r.Target x) : x ∈ Icc lo top := by
  refine ⟨(r.range _ hx.1).1,?_⟩
  by_contra! ht
  have hr := r.yrange _ hx.1
  have hy : r.y x ∈ Icc lo ell := ⟨hr.1,hr.2.le⟩
  have he := g.high _ hy ⟨le_rfl,top_six.le⟩ ⟨ht.le,(r.range _ hx.1).2⟩ ht
  dsimp only at he
  rw [F_zero g hx] at he
  have hh := (g.sign _ ⟨lo_ell.le.trans ell_top.le,le_rfl⟩ _ hy).mp he
  have hν := r.short_mem _ hx.1
  have hm := g.Qmono.monotoneOn ⟨le_rfl,lo_ell.le.trans (ell_top.le.trans top_six.le)⟩
    (r.range _ hν) (r.range _ hν).1
  rw [r.b_zero _ hx.1 (upper_falls hx.1 (ell_top.le.trans ht.le))] at hh
  linarith only [g.qLo,hm,W_ge g hν,hh,g.gTop]

lemma target_H {x} (hx : r.Target x) : H (r.y x) = Γ x := by
  have hr := r.yrange _ hx.1
  exact (g.zero _ (target_range g hx) _ ⟨hr.1,hr.2.le⟩).mp (F_zero g hx)

lemma level {x} (hx : r.Target x) (he : ell ≤ x) : Γ x = r.W r.star := by
  rw [← target_H g hx,r.forget _ hx.1 he]
  exact (star_info g).2.1

lemma ell_le : ell < peak := lt_of_lt_of_le (by norm_num [ell]) g.peak_range.1

lemma no_upper_next {x y} (hx : r.Target x) (hy : r.Target y) (he : ell ≤ x)
    (h : x < y) : x < peak ∧ peak < y := by
  have eq := (level g hx he).trans (level g hy (he.trans h.le)).symm
  constructor
  · by_contra! hp
    exact (g.dec ⟨hp,(target_range g hx).2⟩
      ⟨hp.trans h.le,(target_range g hy).2⟩ h).ne eq.symm
  · by_contra! hp
    exact (g.inc ⟨(target_range g hx).1,h.le.trans hp⟩
      ⟨(target_range g hy).1,hp⟩ h).ne eq

lemma high_fixed {x} (hx : r.Target x) (hp : peak ≤ x) : r.next x = x :=
  ((r.repeat_up x hx.1).eq_or_lt.elim id (fun h =>
    (not_lt_of_ge hp (no_upper_next g hx (repeat_target hx) ((ell_le g).le.trans hp) h).1).elim)).symm

lemma high_W {x} (hx : r.Target x) (hp : peak ≤ x) : r.W x = Q x :=
  fixed_W hx.1 (upper_falls hx.1 ((ell_le g).le.trans hp)) (high_fixed g hx hp)

lemma follow_falls {x y} (hx : r.Target x) (hy : r.Target y) (he : x < ell)
    (h : r.y x < y) : r.Falls y := by
  rcases lt_or_ge y ell with hy'|hy'
  · have hxI : x ∈ Icc lo ell := ⟨(target_range g hx).1,he.le⟩
    have hyI : y ∈ Icc lo ell := ⟨(target_range g hy).1,hy'.le⟩
    rw [Falls,min_eq_left hy'.le]
    apply (r.down _ hy.1).lt_of_ne
    intro ha
    have hh := g.Hmono ⟨(r.yrange _ hx.1).1,(r.yrange _ hx.1).2.le⟩ hyI h
    have hG := target_H g hy
    rw [ha] at hG
    rw [hG,target_H g hx] at hh
    have lt := (g.inc.lt_iff_lt ⟨hxI.1,he.le.trans (ell_le g).le⟩
      ⟨hyI.1,hy'.le.trans (ell_le g).le⟩).mp hh
    have hd : F r.z x x < F r.z y y := g.diag hxI hyI lt
    have h0 := F_zero g hy
    rw [ha] at h0
    rw [h0] at hd
    have hl := (g.sign _ (target_range g hx) _ hxI).mp hd
    rw [← target_H g hx] at hl
    exact not_lt_of_ge (g.Hmono.monotoneOn
      ⟨(r.yrange _ hx.1).1,(r.yrange _ hx.1).2.le⟩ hxI (r.down _ hx.1)) hl
  exact upper_falls hy.1 hy'

lemma next_falls {x} (hx : r.Target x) (hf : r.Falls x) : r.Falls (r.next x) := by
  rcases lt_or_ge x ell with h|h
  · exact follow_falls g hx (repeat_target hx) h
      ((lt_min_iff.mp hf).1.trans_le (r.repeat_up _ hx.1))
  exact upper_falls (repeat_target hx).1 (h.trans (r.repeat_up _ hx.1))

lemma target_cap {B : ℝ} (bd : ∀ t, r.Target t → Q t ≤ B)
    {x} (hx : r.Target x) (hf : r.Falls x) : r.W x ≤ B := by
  apply sub_nonpos.mp
  apply no_growth (fun t => r.Target t ∧ r.Falls t) (fun t => r.W t - B)
    (C := 40-B) _ _ x ⟨hx,hf⟩
  · intro z hz
    exact sub_le_sub (r.wb z hz.1.1).2 le_rfl
  · rintro z ⟨hz,hf⟩ hd
    refine ⟨r.next z,⟨repeat_target hz,next_falls g hz hf⟩,?_⟩
    dsimp only at hd ⊢
    linarith only [hd,bd z hz,repeat_formula hz.1 hf]

lemma low_cap {x} (hx : r.Target x) (hl : x < ell) (hf : r.Falls x) : r.W x < 6.236 := by
  have hcap : ∀ t, r.Target t → Q t ≤ 6.559 := by
    intro t ht
    have hm := g.Qmono.monotoneOn (r.range _ ht.1) ⟨lo_ell.le.trans ell_top.le,top_six.le⟩
      (target_range g ht).2
    exact hm.trans g.qTop.le
  have hb := target_cap g hcap (repeat_target hx) (next_falls g hx hf)
  linarith only [hb,(low_Q g ⟨(target_range g hx).1,hl.le⟩).2,repeat_formula hx.1 hf]

lemma jump {x} (hx : r.Target x) (hl : x < ell) (hf : r.Falls x) (hw : 6.1274 < r.W x) :
    x < r.next x ∧ r.W (r.next x) = 4 * r.W x - 3 * Q x := by
  have hq := (low_Q g ⟨(target_range g hx).1,hl.le⟩).2
  exact ⟨(r.repeat_up _ hx.1).lt_of_ne (fun e =>
    (hq.trans hw).ne (fixed_W hx.1 hf e.symm).symm),
    by linarith only [repeat_formula hx.1 hf]⟩

end MarkovEquilibrium.Revision.Seven.Game.System
