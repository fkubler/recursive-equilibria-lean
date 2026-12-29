import MarkovEquilibrium.Revision.SevenGame

/-! Appendix B.3, Steps 3–5. Inverse H is used in place of Y. All
recursions are evaluated on reachable states only. We may include any
state with V₁ = 0 among the targets, even if its predecessor is unknown. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Game
open Set
set_option maxHeartbeats 1500000

lemma lo_ell : lo < ell := by norm_num [lo,ell]
lemma ell_top : ell < top := by norm_num [ell,top]
lemma top_six : top < 6 := by norm_num [top]
lemma rho_pos : 0 < ρ * (9/10)^2 := by norm_num [ρ,α,P]
lemma rho_lt : ρ * (9/10)^2 < 1/4 := by norm_num [ρ,α,P]

/-- A positive discrepancy cannot double forever while remaining bounded. -/
lemma no_growth (p : ℝ → Prop) (f : ℝ → ℝ) {C : ℝ}
    (bd : ∀ x, p x → f x ≤ C)
    (step : ∀ x, p x → 0 < f x → ∃ y, p y ∧ 2*f x ≤ f y) :
    ∀ x, p x → f x ≤ 0 := by
  intro x hx
  let T := f '' {z | p z}
  have ht : BddAbove T := ⟨C,by rintro _ ⟨y,hy,rfl⟩; exact bd _ hy⟩
  have ub (z) (hz : p z) : f z ≤ sSup T := le_csSup ht ⟨z,hz,rfl⟩
  by_contra! h
  have hs : 0 < sSup T := h.trans_le (ub x hx)
  have hu : sSup T ≤ sSup T / 2 := by
    apply csSup_le (show T.Nonempty from ⟨_,x,hx,rfl⟩)
    rintro _ ⟨z,hz,rfl⟩
    rcases le_or_gt (f z) 0 with h₀|h₀
    · exact h₀.trans (half_pos hs).le
    obtain ⟨y,hy,he⟩ := step z hz h₀
    linarith only [he,ub y hy]
  linarith only [hs,hu]

namespace System
variable {r : System} {Γ : ℝ → ℝ} {peak : ℝ} (g : Geometry r.z Γ peak)

def Target (r : System) (x : ℝ) := x ∈ r.S ∧ r.V x = 0
def Falls (r : System) (x : ℝ) := r.y x < min x ell
def star (r : System) := r.next (r.y ell)

lemma upper_falls {x} (hx : x ∈ r.S) (he : ell ≤ x) : r.Falls x := by
  rw [Falls,min_eq_right he]
  exact (r.yrange _ hx).2

lemma repeat_target {x} (hx : r.Target x) : r.Target (r.next x) := by
  refine ⟨r.repeat_mem _ hx.1,?_⟩
  rcases (r.repeat_up _ hx.1).eq_or_lt with he|he
  · exact (congrArg r.V he.symm).trans hx.2
  exact r.repeat_zero _ hx.1 he

lemma repeat_formula {x} (hx : x ∈ r.S) (hf : r.Falls x) :
    r.W x = 3/4 * Q x + 1/4 * r.W (r.next x) := by
  rw [r.eq69 x hx,r.b_zero x hx hf,sub_self,mul_zero,add_zero]

lemma fixed_W {x} (hx : x ∈ r.S) (hf : r.Falls x) (he : r.next x = x) : r.W x = Q x := by
  have h := repeat_formula hx hf
  rw [he] at h
  linarith only [h]

lemma W_next {x} (hx : x ∈ r.S) :
    3/4 * Q x + 1/4 * r.W (r.next x) ≤ r.W x := by
  exact (le_add_of_nonneg_right (mul_nonneg rho_pos.le
    (sub_nonneg.mpr (r.b_nn _ hx)))).trans_eq (r.eq69 x hx).symm

include g

lemma W_ge {x} (hx : x ∈ r.S) : Q x ≤ r.W x := by
  apply sub_nonpos.mp
  apply no_growth (fun z => z ∈ r.S) (fun z => Q z - r.W z) (C := Q 6) _ _ x hx
  · intro z hz
    exact (sub_le_self _ (r.wb _ hz).1).trans
      (g.Qmono.monotoneOn (r.range _ hz) ⟨lo_ell.le.trans (ell_top.le.trans top_six.le),le_rfl⟩
        (r.range _ hz).2)
  · intro z hz hd
    refine ⟨r.next z,r.repeat_mem _ hz,?_⟩
    have hm := g.Qmono.monotoneOn (r.range _ hz) (r.range _ (r.repeat_mem _ hz)) (r.repeat_up _ hz)
    dsimp only at hd ⊢
    linarith only [hd,hm,W_next hz]

lemma low_Q {x} (hx : x ∈ Icc lo ell) : 6.1263 < Q x ∧ Q x < 6.1274 := by
  have he := ell_top.le.trans top_six.le
  have hi : x ∈ Icc lo 6 := ⟨hx.1,hx.2.trans he⟩
  exact ⟨g.qLo.trans_le (g.Qmono.monotoneOn ⟨le_rfl,lo_ell.le.trans he⟩ hi hx.1),
    (g.Qmono.monotoneOn hi ⟨lo_ell.le,he⟩ hx.2).trans_lt g.qEll⟩

lemma low_G {x} (hx : x ∈ Icc lo ell) : 6.1668 < Γ x ∧ Γ x < 6.1673 := by
  have he : ell ≤ peak := le_trans (by norm_num [ell]) g.peak_range.1
  have hi : x ∈ Icc lo peak := ⟨hx.1,hx.2.trans he⟩
  exact ⟨g.gLo.trans_le (g.inc.monotoneOn ⟨le_rfl,lo_ell.le.trans he⟩ hi hx.1),
    (g.inc.monotoneOn hi ⟨lo_ell.le,he⟩ hx.2).trans_lt g.gEll.2⟩

lemma low_neg {x y} (hx : x ∈ Icc lo ell) (hy : y ∈ Icc lo ell) (he : H y ≤ Q x) :
    F r.z x y < 0 :=
  (g.sign x ⟨hx.1,hx.2.trans ell_top.le⟩ y hy).mpr
    (he.trans_lt (by linarith only [(low_Q g hx).2,(low_G g hx).1]))

lemma not_both {x} (hx : x ∈ r.S) (hy : r.y x = x) (h : r.next x = x) : False := by
  have h₁ := r.eq68 x hx
  have h₂ := r.eq69 x hx
  have hb := r.b_nn x hx
  have hI := r.yrange x hx
  simp only [hy,h] at h₁ h₂ hb hI
  have ht : x ∈ Icc lo ell := ⟨hI.1,hI.2.le⟩
  have hl : H x ≤ Q x := by
    linarith only [h₂,hb,mul_le_mul_of_nonneg_right rho_lt.le (sub_nonneg.mpr hb)]
  have hn := low_neg g ht ht hl
  linarith only [h₁,hn,r.nn x hx,mul_le_mul_of_nonneg_right rho_lt.le (r.nn x hx)]

/-- Step 4b. A fall followed by no adjustment would force a bounded
nonnegative wealth to increase faster than geometrically. -/
lemma no_stay {x} (hx : x ∈ r.S) (hl : x < ell) (he : r.next x = x)
    (hw : H x = r.W x) : False := by
  let p := fun t => t ∈ r.S ∧ t < ell ∧ r.next t = t ∧ H t = r.W t
  have step (t) (ht : p t) : ∃ u, p u ∧ 2 * r.V t < r.V u := by
    obtain ⟨ht,hl,he,hw⟩ := ht
    have hy : r.y t < t := (r.down _ ht).lt_of_ne (fun h => not_both g ht h he)
    have hf : r.Falls t := by rw [Falls,min_eq_left hl.le]; exact hy
    have htI : t ∈ Icc lo ell := ⟨(r.range _ ht).1,hl.le⟩
    have hyI : r.y t ∈ Icc lo ell := ⟨(r.yrange _ ht).1,(r.yrange _ ht).2.le⟩
    have hh : H (r.y t) ≤ Q t := (g.Hmono hyI htI hy).le.trans_eq
      (hw.trans (fixed_W ht hf he))
    have hn := low_neg g htI hyI hh
    have eq := r.eq68 t ht
    rw [he] at eq
    have hs := r.short_mem t ht
    have hv : 2 * r.V t < r.V (r.next (r.y t)) := by
      linarith only [hn,eq,r.nn _ ht,mul_le_mul_of_nonneg_right rho_lt.le (r.nn _ hs)]
    have ha : r.next (r.y t) = r.y t := (r.short_up _ ht).eq_or_lt.elim Eq.symm
      (fun h => by exfalso; linarith only [r.short_zero _ ht h,hv,r.nn _ ht])
    refine ⟨_,?_,hv⟩
    rw [ha] at hs ⊢
    exact ⟨hs,(r.yrange _ ht).2,ha,(r.b_zero _ ht hf).trans (congrArg r.W ha)⟩
  obtain ⟨C,hC⟩ := r.bounded
  obtain ⟨u,hu,hv⟩ := step x ⟨hx,hl,he,hw⟩
  have hn := no_growth p r.V (C := C) (fun t ht => hC _ ht.1)
    (fun t ht _ => by obtain ⟨v,hv,h⟩ := step t ht; exact ⟨v,hv,h.le⟩) _ hu
  linarith only [hv,hn,r.nn _ hx]

lemma short_rise {x} (hx : x ∈ r.S) : r.y x < r.next (r.y x) := by
  apply (r.short_up x hx).lt_of_ne
  intro h
  rcases (r.down _ hx).eq_or_lt with he|he
  · rw [he] at h
    exact not_both g hx he h.symm
  have hs := r.short_mem _ hx
  rw [← h] at hs
  exact no_stay g hs (r.yrange _ hx).2 h.symm
    ((r.b_zero _ hx (lt_min he (r.yrange _ hx).2)).trans (congrArg r.W h.symm))

lemma short_target {x} (hx : x ∈ r.S) : r.Target (r.next (r.y x)) :=
  ⟨r.short_mem _ hx,r.short_zero _ hx (short_rise g hx)⟩

lemma F_zero {x} (hx : r.Target x) : F r.z x (r.y x) = 0 := by
  have h := r.eq68 _ hx.1
  rw [hx.2,(repeat_target hx).2,(short_target g hx.1).2,mul_zero,mul_zero,add_zero,add_zero] at h
  exact h.symm

end System
end MarkovEquilibrium.Revision.Seven.Game
