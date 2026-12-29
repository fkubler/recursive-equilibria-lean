import Mathlib
/-! An explicit one dimensional index reduction for Appendix C.2. The
difference of two distances replaces the subdivision into components.
Each zero between oppositely labelled endpoints is exactly a midpoint. -/
noncomputable section
open Set Real Classical Metric Filter
open scoped Topology
namespace MarkovEquilibrium.Revision.Central.Index

lemma nearest {A : Set ℝ} (hc : IsClosed A) {p n t : ℝ}
    (hp : p ∈ A) (hn : n ∉ A) (he : infDist t A = dist t p)
    (h : p + n = 2*t) :
    ∀ᶠ y in 𝓝 t, infDist y A = dist y p := by
  have hh : 0 < infDist n A := (hc.not_mem_iff_infDist_pos ⟨p,hp⟩).mp hn
  filter_upwards [Metric.ball_mem_nhds t (half_pos hh)] with y hy
  apply le_antisymm (infDist_le_dist_of_mem hp)
  obtain ⟨z,hz,ez⟩ := hc.exists_infDist_eq_dist ⟨p,hp⟩ y
  have h₁ : dist t p ≤ dist t z := he.symm.trans_le (infDist_le_dist_of_mem hz)
  have h₂ : dist y t < dist n z / 2 :=
    (show dist y t < infDist n A / 2 from hy).trans_le
      (div_le_div_of_nonneg_right (infDist_le_dist_of_mem hz) (by norm_num))
  rw [ez]
  rw [Real.dist_eq,Real.dist_eq] at h₁ h₂ ⊢
  rw [abs_le] at h₁ ⊢
  rcases le_total 0 (t-z) with hx|hx <;> rcases le_total 0 (n-z) with hz'|hz' <;>
    (first | rw [abs_of_nonneg hx] at h₁ | rw [abs_of_nonpos hx] at h₁) <;>
    (first | rw [abs_of_nonneg hz'] at h₂ | rw [abs_of_nonpos hz'] at h₂) <;>
    constructor <;> linarith [le_abs_self (y-t),neg_le_abs (y-t),le_abs_self (y-z),neg_le_abs (y-z)]

lemma labels {f g : ℝ → ℝ} {l u : ℝ} (cf : Continuous f) (cg : Continuous g)
    (lu : l < u) (fl : f l < 0) (gl : 0 < g l) (gu : g u < 0)
    (apart : ∀ t ∈ Icc l u, g t = 0 → f t ≠ 0)
    (avoid : ∀ a b, l ≤ a → a < b → b ≤ u → f a < 0 → 0 < f b → g b = 0 →
      (∀ k ∈ Ioo a b, 0 < g k) → False) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ φ l < 0 ∧
      (∀ t ∈ Icc l u, g t = 0 → 0 < φ t * f t) ∧
      ∀ t ∈ Icc l u, 0 < g t → φ t = 0 → ∀ᶠ y in 𝓝 t, φ y = t-y := by
  let C := Icc l u ∩ {x | g x = 0}
  let P := insert (u+1) (C ∩ {x | 0 ≤ f x})
  let N := insert l (C ∩ {x | f x ≤ 0})
  have cc : IsClosed C := isClosed_Icc.inter (isClosed_eq cg continuous_const)
  have cp : IsClosed P := isClosed_singleton.union (cc.inter (isClosed_le continuous_const cf))
  have cn : IsClosed N := isClosed_singleton.union (cc.inter (isClosed_le cf continuous_const))
  have pn : P.Nonempty := ⟨u+1,mem_insert _ _⟩
  have nn : N.Nonempty := ⟨l,mem_insert _ _⟩
  have dis (x : ℝ) (hp : x ∈ P) (hn : x ∈ N) : False := by
    rcases hp with e|⟨hc,hf⟩ <;> rcases hn with e'|⟨hc',hf'⟩
    · change x = u+1 at e
      change x = l at e'
      linarith
    · change x = u+1 at e
      linarith [hc'.1.2]
    · change x = l at e'
      exact gl.ne' (e' ▸ hc.2)
    · exact apart _ hc.1 hc.2 (le_antisymm hf' hf)
  let φ := fun x => (infDist x N - infDist x P)/2
  have neg x (hx : x ∈ N) : φ x < 0 := by
    have hh := (cp.not_mem_iff_infDist_pos pn).mp (fun e => dis x e hx)
    unfold φ
    rw [infDist_zero_of_mem hx]
    linarith
  have pos x (hx : x ∈ P) : 0 < φ x := by
    have hh := (cn.not_mem_iff_infDist_pos nn).mp (fun e => dis x hx e)
    unfold φ
    rw [infDist_zero_of_mem hx]
    linarith
  refine ⟨φ,((continuous_infDist_pt N).sub (continuous_infDist_pt P)).div_const _,
    neg l (mem_insert _ _),?_,?_⟩
  · intro t ht he
    rcases lt_or_gt_of_ne (apart t ht he) with h|h
    · exact mul_pos_of_neg_of_neg (neg t (.inr ⟨⟨ht,he⟩,h.le⟩)) h
    exact mul_pos (pos t (.inr ⟨⟨ht,he⟩,h.le⟩)) h
  intro t ht hg hφ
  obtain ⟨p,hp,ep⟩ := cp.exists_infDist_eq_dist pn t
  obtain ⟨n,hn,en⟩ := cn.exists_infDist_eq_dist nn t
  have hpn : p ≠ n := fun e => dis n (e ▸ hp) hn
  have ed : dist t p = dist t n := by unfold φ at hφ; linarith
  have mid : p+n = 2*t := by
    rw [Real.dist_eq,Real.dist_eq,abs_eq_abs] at ed
    rcases ed with e|e
    · exact (hpn (by linarith)).elim
    linarith
  have order : p < n := by
    apply lt_of_not_ge
    intro he
    have hnt : n < t := by linarith [lt_of_le_of_ne he hpn.symm]
    have htp : t < p := by linarith
    have nl : l ≤ n := by rcases hn with hn|hn; exact le_of_eq (Eq.symm hn); exact hn.1.1.1
    have nf : f n < 0 := by
      rcases hn with hn|⟨hc,hf⟩
      · change n = l at hn; rwa [hn]
      exact lt_of_le_of_ne hf (apart _ hc.1 hc.2)
    have no (k : ℝ) (hk : k ∈ Ioo n p) (hku : k ≤ u) : g k ≠ 0 := by
      intro h0
      have hc : k ∈ C := ⟨⟨nl.trans hk.1.le,hku⟩,h0⟩
      have he' : dist t p ≤ dist t k := by
        rcases le_total 0 (f k) with h|h
        · exact ep.symm.trans_le (infDist_le_dist_of_mem (.inr ⟨hc,h⟩))
        exact ed.trans_le (en.symm.trans_le (infDist_le_dist_of_mem (.inr ⟨hc,h⟩)))
      rw [Real.dist_eq,Real.dist_eq] at he'
      exact (not_lt.mpr he') (abs_lt.mpr ⟨by linarith [neg_le_abs (t-p),hk.2],
        by linarith [neg_le_abs (t-p),hk.2,hk.1]⟩)
    have gp (k : ℝ) (hk : k ∈ Ioo n p) (hku : k ≤ u) : 0 < g k := by
      apply lt_of_not_ge
      intro h
      rcases le_total t k with he|he
      · obtain ⟨z,hz,h0⟩ := intermediate_value_Icc' he cg.continuousOn
          (show 0 ∈ Icc (g k) (g t) from ⟨h,hg.le⟩)
        exact no z ⟨hnt.trans_le hz.1,hz.2.trans_lt hk.2⟩ (hz.2.trans hku) h0
      obtain ⟨z,hz,h0⟩ := intermediate_value_Icc he cg.continuousOn
        (show 0 ∈ Icc (g k) (g t) from ⟨h,hg.le⟩)
      exact no z ⟨hk.1.trans_le hz.1,hz.2.trans_lt htp⟩ (hz.2.trans ht.2) h0
    rcases hp with hp|⟨hc,hf⟩
    · change p = u+1 at hp
      exact gu.asymm (gp u ⟨hnt.trans_le ht.2,by linarith⟩ le_rfl)
    exact avoid n p nl (hnt.trans htp) hc.1.2 nf
      (lt_of_le_of_ne hf (apart _ hc.1 hc.2).symm) hc.2
      (fun x hx => gp x hx (hx.2.le.trans hc.1.2))
  have hpt : p < t := by linarith
  have htn : t < n := by linarith
  filter_upwards [nearest cp hp (dis n · hn) ep mid,
    nearest cn hn (dis p hp) en (by linarith),Ioo_mem_nhds hpt htn] with y yp yn hy
  unfold φ
  rw [yp,yn,Real.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr hy.2),abs_of_pos (sub_pos.mpr hy.1)]
  linarith

end MarkovEquilibrium.Revision.Central.Index
