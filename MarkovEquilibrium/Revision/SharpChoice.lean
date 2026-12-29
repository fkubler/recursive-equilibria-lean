import MarkovEquilibrium.Revision.SharpAllocation

/-! Selection in the limiting branch problems, Appendix B.4 Steps 8 and 9. -/
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots
open Filter Set Topology
set_option maxHeartbeats 2400000

structure Criteria {γ ι : ℝ} (q : Setup γ ι) (a m b : ℝ) : Prop where
  band : Band γ q.d q.t q.K a m b
  top : ψ γ b < q.D
  bar : ∀ y ∈ Icc a b, 0 < q.bar y
  cLow : ∀ y ∈ Icc a m, q.effectiveC y < q.S₁
  cHigh : q.S₁ < q.effectiveC b
  aLow : ∀ y ∈ Icc m b, q.ae y < q.S₂
  aHigh : q.S₂ < q.ae a

namespace Criteria
variable {γ ι a m b x y A C : ℝ} {i : Bool} {q : Setup γ ι} (k : Criteria q a m b)
include k

lemma bp : 0 < b := (k.band.ap.trans k.band.ac).trans k.band.cb

lemma slack (r : Reduced q i x y A C) (hy : b ≤ y) : q.S₁ < q.wc x y C := by
  have h := k.cHigh
  rw [Setup.ce_root k.bp k.band.rb] at h
  have hd := k.top.trans q.dom
  have hv : ψ γ b ≤ ψ γ y :=
    hy.eq_or_lt.elim (fun he => by rw [he]) (fun ht => (psi_inc q.risk k.bp ht).le)
  have hxx : q.xa b ≤ q.xa y :=
    one_div_le_one_div_of_le (Setup.gp r.domain)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hv q.tp.le) 1)
  exact h.trans_le (Setup.wc_mono (one_div_pos.mpr (Setup.gp hd)) k.bp (hxx.trans r.x_ge) hy r.c)


lemma high (r : Reduced q true x y A C) :
    y = b ∧ A = 1 ∧ C = 1 ∧ q.S₁ < q.wc x y C := by
  by_cases hy : b ≤ y
  · have hs := k.slack r hy
    have hc := le_antisymm (le_of_not_gt fun h => hs.ne' (r.riseC rfl h)) r.c
    have he := r.compare.mpr (hc.trans_le r.a)
    have hb := le_antisymm (le_of_not_gt fun h => not_le.mpr (k.band.right y h) he) hy
    have ha : A ≤ C := le_of_not_gt (fun h => by
      have hn := r.sign.mpr h
      rw [hb,k.band.rb] at hn
      exact (lt_irrefl _ hn))
    exact ⟨hb,le_antisymm (ha.trans_eq hc) r.a,hc,hs⟩
  have hb := lt_of_not_ge hy
  have ha : a ≤ y := by
    by_contra! h
    have hk := k.band.left y r.yp h
    have ht := r.sign.mp hk
    have hpos : 0 < q.bar y := by
      have hv : ψ γ y < q.D := (psi_inc q.risk r.yp hb).trans k.top
      have hfg : f γ q.d q.K y < g γ q.t y := by
        rw [Setup.res_fact r.yp] at hk
        exact sub_neg.mp (neg_of_mul_neg_left
          (neg_of_mul_neg_left hk (add_pos one_pos (Real.rpow_pos_of_pos r.yp _)).le) q.kp.le)
      exact add_pos (mul_pos q.θp (sub_pos.mpr hv))
        (div_pos (mul_pos q.theta (sub_pos.mpr hfg)) q.tp)
    have he := r.riseA rfl (r.c.trans_lt ht)
    rw [r.wa_eq] at he
    exact (mul_pos (Real.rpow_pos_of_pos r.xp _) hpos).ne' he
  have hp := mul_pos (Real.rpow_pos_of_pos r.xp γ) (k.bar y ⟨ha,hb.le⟩)
  rw [← r.wa_eq] at hp
  have he := le_antisymm (le_of_not_gt fun h => hp.ne' (r.riseA rfl h)) r.a
  have hm : y ≤ m := le_of_not_gt fun ht => not_le.mpr (r.sign.mp (k.band.after y ht hb))
    (he.trans_le r.c)
  have hc := r.short1 rfl
  rw [r.wc_ce he] at hc
  exact (not_le.mpr (k.cLow _ ⟨ha,hm⟩) hc).elim


lemma bottom (r : Reduced q false x y A C) (hy : y ≤ a) : q.S₂ < q.wa x y C := by
  have h := k.aHigh
  rw [Setup.ae_root k.band.ap k.band.ra] at h
  have ht := (psi_inc q.risk k.band.ap (k.band.ac.trans k.band.cb)).trans k.top
  have hψ : ψ γ y ≤ ψ γ a :=
    hy.eq_or_lt.elim (fun he => by rw [he]) (fun he => (psi_inc q.risk r.yp he).le)
  have hw := (W2_anti q.risk q.tp q.θp q.Dp q.room).antitoneOn
    (show ψ γ y ∈ Icc 0 q.D from ⟨(psi_p r.yp).le,hψ.trans ht.le⟩)
    (show ψ γ a ∈ Icc 0 q.D from ⟨(psi_p k.band.ap).le,ht.le⟩) hψ
  have hf : f γ q.d q.K y ≤ g γ q.t y := by
    apply le_of_mul_le_mul_left _ r.xp
    rw [r.xf,r.constC rfl,r.xg]
    exact r.factor
  have hr := k.band.ap
  rw [r.wa_eq]
  apply lt_of_lt_of_le (h.trans_le hw)
  exact mul_le_mul
    (Real.rpow_le_rpow (one_div_pos.mpr (Setup.gp r.domain)).le r.x_ge
      (show 0 ≤ γ by linarith [q.risk]))
    (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg q.theta.le (sub_nonneg.mpr hf)) q.tp.le))
    (mul_nonneg q.θp.le (sub_nonneg.mpr (hψ.trans ht.le)))
    (Real.rpow_pos_of_pos r.xp γ).le

lemma low (r : Reduced q false x y A C) :
    y = a ∧ A = 1 ∧ C = 1 ∧ q.S₂ < q.wa x y C := by
  have hc := r.constC rfl
  have he := r.compare.mpr (hc.trans_le r.a)
  have hb : y ≤ b := le_of_not_gt fun h => not_le.mpr (k.band.right _ h) he
  by_cases hy : y ≤ a
  · have hw := k.bottom r hy
    have ha := le_antisymm (le_of_not_gt fun h => hw.ne' (r.bindA rfl h)) r.a
    have ha' : a ≤ y := le_of_not_gt fun h =>
      (r.sign.mp (k.band.left y r.yp h)).ne (hc.trans ha.symm)
    exact ⟨le_antisymm hy ha',ha,hc,hw⟩
  have hm : m ≤ y := le_of_not_gt fun h =>
    not_le.mpr (k.band.before y (lt_of_not_ge hy) h) he
  have hw := r.short2 rfl
  rw [r.wa_ae hc] at hw
  exact (not_le.mpr (k.aLow _ ⟨hm,hb⟩) hw).elim


def selection : Selection q where
  y := fun i => if i then b else a
  pos := by rintro (_|_); exact k.band.ap; exact k.bp
  diff := k.band.ac.trans k.band.cb
  sl := by
    rintro (_|_)
    · exact (psi_inc q.risk k.band.ap (k.band.ac.trans k.band.cb)).trans k.top
    · exact k.top
  root := by rintro (_|_); exact k.band.ra; exact k.band.rb
  simple := by rintro (_|_); exact k.band.da; exact k.band.db
  chosen := by
    rintro (_|_) x y A C r
    · obtain ⟨hy,ha,hc,hw⟩ := k.low r
      exact ⟨hy,ha,hc,by simp,fun _ => hw⟩
    obtain ⟨hy,ha,hc,hw⟩ := k.high r
    exact ⟨hy,ha,hc,fun _ => hw,by simp⟩

end Criteria

end MarkovEquilibrium.Revision.ThreeRoots
