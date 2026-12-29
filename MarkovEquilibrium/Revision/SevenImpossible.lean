import MarkovEquilibrium.Revision.SevenNear
import MarkovEquilibrium.Revision.SevenLong

/-! Appendix B.3, Step 8. The last long-return equations force a
contradiction in both cases for the last adjustment at a. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Game.System
open Set
set_option maxHeartbeats 1500000
variable {r : System} {Γ : ℝ → ℝ} {peak : ℝ} (g : Geometry r.z Γ peak)
include g


omit g in
lemma ba' (r : System) : r.a7 ∈ Icc 0.99 1 :=
  ⟨by linarith only [r.ba.1],r.ba.2⟩

omit g in
lemma bz' (r : System) : r.z ∈ Icc 0.69 0.71 :=
  ⟨by linarith only [r.bz.1],by linarith only [r.bz.2]⟩

omit g in
lemma a7_lower (r : System) : ell ≤ r.a7 :=
  (show ell ≤ 0.99 by norm_num [ell]).trans r.ba'.1

omit g in
lemma eq82_ref :
    B Shock.f 0.7 + 9/10 * (B Shock.g 1 + 6/5 * Q Xhat) = 0 := by
  have hd : B Shock.d ell = 0 := by norm_num [B,m,C,floor,u,κ,ell]
  have he := base.e₄
  change B Shock.f (7/10) + 9/10 * (B Shock.g 1 + 9/10 * σ Xhat) = 0 at he
  rw [show (7:ℝ)/10 = 0.7 by norm_num] at he
  rw [Q,min_eq_right (by norm_num [ell,Xhat]),hd]
  linarith only [he]

lemma smaller (hw : r.W (r.next r.a7) = Q (r.next r.a7))
    (hx : r.next r.a7 < Xhat) : r.star < 1 := by
  apply (star_below g).mpr
  by_contra! hz
  have hf := Bf_anti.antitoneOn ⟨by norm_num,by norm_num⟩ r.bz' hz
  have hg := Bg_mono.monotoneOn r.ba' ⟨by norm_num,le_rfl⟩ r.ba.2
  have hq := g.Qmono (r.range _ r.long) ⟨by norm_num [lo,Xhat],by norm_num [Xhat]⟩ hx
  linarith only [eq82_ref,r.eq82,hw,hf,hg,hq]

lemma larger (ha : r.a7 = 1) (hw : r.W (r.next r.a7) = Q (r.next r.a7))
    (hx : Xhat < r.next r.a7) : 1 < r.star := by
  apply (star_above g).mpr
  by_contra! hz
  have hf := Bf_anti.antitoneOn r.bz' ⟨by norm_num,by norm_num⟩ hz
  have hq := g.Qmono ⟨by norm_num [lo,Xhat],by norm_num [Xhat]⟩ (r.range _ r.long) hx
  have h := r.eq82
  rw [hw,ha] at h
  rw [ha] at hq
  linarith only [eq82_ref,h,hf,hq]

lemma star_inc : r.star ∈ Icc lo peak :=
  ⟨target_lo g (starT g),by linarith only [star_high g,g.peak_range.1]⟩
lemma one_inc : (1:ℝ) ∈ Icc lo peak :=
  ⟨by norm_num [lo],by linarith only [g.peak_range.1]⟩

lemma no_hold (h : r.a7 = r.next r.a7) : False := by
  have ha : r.a7 ∈ r.S := h.symm ▸ r.long
  have hw := fixed_W r.long (upper_falls r.long (r.a7_lower.trans r.long_up))
    (congrArg r.next h.symm)
  have hs := smaller g hw (by rw [← h]; exact r.ba.2.trans_lt (by norm_num [Xhat]))
  have hg := g.inc (star_inc g) (one_inc g) hs
  have hy := r.yrange _ (starT g).1
  rw [r.forget _ (starT g).1 (star_lower g)] at hy
  have hf := (g.sign 1 ⟨by norm_num [lo],by norm_num [top]⟩ _
    ⟨hy.1,hy.2.le⟩).mpr (by rw [(star_info g).2.1,← star_level g]; exact hg)
  have hd : F r.z r.a7 (r.y ell) - F r.z 1 (r.y ell) = φ r.a7 - φ 1 := by
    unfold F
    rw [min_eq_right r.a7_lower,min_eq_right (by norm_num [ell])]
    ring
  have hb := r.eq68 _ ha
  have he := r.eq81
  have hv : r.V (r.next (r.y ell)) = 0 := (starT g).2
  rw [r.forget _ ha r.a7_lower,hv,mul_zero,← h] at hb
  rw [← h] at he
  linarith only [he,hb,hd,hf,g.phi_bound _ r.ba',Ag_bound r.ba',r.ba.2]

lemma no_rise (h : r.a7 < r.next r.a7) : False := by
  have ha : r.a7 = 1 := by linarith only [r.eq81,r.long_zero h,Ag_bound r.ba',r.ba.2]
  have hx : r.Target (r.next r.a7) := ⟨r.long,r.long_zero h⟩
  have he := (level g hx (r.a7_lower.trans r.long_up)).trans (star_level g).symm
  rcases le_total (r.next r.a7) peak with hu|hu
  · have he' := g.inc.injOn ⟨target_lo g hx,hu⟩ (star_inc g) he
    have hw : r.W (r.next r.a7) = Q (r.next r.a7) := by
      rw [he',← star_level g,star_eq g]
    have hs := smaller g hw (by rw [he']; exact (star_high g).trans (by norm_num [Xhat]))
    linarith only [he',hs,h,ha]
  have hw := high_W g hx hu
  have h₁ : r.next r.a7 ∈ Icc peak top := ⟨hu,(target_range g hx).2⟩
  have h₂ : Xhat ∈ Icc peak top :=
    ⟨g.peak_range.2.trans (by norm_num [Xhat]),by norm_num [Xhat,top]⟩
  rcases lt_trichotomy (r.next r.a7) Xhat with ht|ht|ht
  · have hs := g.inc (star_inc g) (one_inc g) (smaller g hw ht)
    linarith only [hs,g.dec h₁ h₂ ht,g.match_X,he]
  · have hs := g.inc.injOn (star_inc g) (one_inc g)
      (he.symm.trans ((congrArg Γ ht).trans g.match_X))
    have hf : r.next r.a7 = r.a7 := by rw [ha,← hs,star_fixed g]
    exact h.ne hf.symm
  · have hs := g.inc (one_inc g) (star_inc g) (larger g ha hw ht)
    linarith only [hs,g.dec h₂ h₁ ht,g.match_X,he]

omit g in
theorem impossible (r : System) {Γ : ℝ → ℝ} {peak : ℝ} (g : Geometry r.z Γ peak) : False :=
  r.long_up.eq_or_lt.elim (no_hold g) (no_rise g)

end MarkovEquilibrium.Revision.Seven.Game.System
