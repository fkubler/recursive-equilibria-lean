import MarkovEquilibrium.Revision.CentralReduction
import MarkovEquilibrium.Revision.JumpLastZero

/-! Scalar signs used in the index argument in Appendix C.2.
The clamps on stationary corrections detect a shortfall in either
coordinate. Nonnegative corrections permit us to remove the positive
part in the Bellman equation. -/
noncomputable section
open Set Classical
namespace MarkovEquilibrium.Revision.Central.Box
open Sweep TwoAcyclic
variable {S : Type*} [Fintype S] [Nonempty S] {p : Problem S} (d : Box p)

omit [Nonempty S] in
def stationaryX (V : ℝ → S → ℝ) (t : ℝ) (i : S) :=
  clamp d.lo (d.a i) (t - V t i)

omit [Nonempty S] in
def stationaryY (W : ℝ → S → ℝ) (t : ℝ) (i : S) :=
  clamp (d.b i) d.hi (t + W t i)

def f (V : ℝ → S → ℝ) (t : ℝ) :=
  t - Finset.univ.sup' Finset.univ_nonempty (stationaryX d V t)

def g (W : ℝ → S → ℝ) (t : ℝ) :=
  Finset.univ.inf' Finset.univ_nonempty (stationaryY d W t) - t

lemma span : d.lo < d.hi := by
  obtain ⟨i⟩ := ‹Nonempty S›
  exact (d.order i).1.trans ((d.order i).2.1.trans (d.order i).2.2)

lemma cropped_bound (u v : S → ℝ)
    (fix : ∀ i, v i = u i + p.q.Q i (fun j => max 0 (v j)))
    (cap : ∀ i, u i ≤ (1-p.q.β)*d.M) (i : S) :
    v i ≤ u i + p.q.β*d.M := by
  let y := fun j => max 0 (v j)
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  have hu : y k ≤ d.M := by
    by_contra! lt
    have pv : 0 < v k :=
      (lt_max_iff.mp (d.pos.trans lt)).resolve_left (lt_irrefl _)
    have hq := p.q.upper k (v := y) (le_max_left _ _)
      (fun s => hk s (Finset.mem_univ _))
    have he : v k = u k + p.q.Q k y := fix k
    have hy : y k = v k := max_eq_right pv.le
    linarith only [he,hy,hq,cap k,mul_pos (sub_pos.mpr p.q.lt) (sub_pos.mpr lt)]
  rw [fix i]
  exact add_le_add le_rfl (p.q.upper i d.pos.le (fun s =>
    (hk s (Finset.mem_univ _)).trans hu))

variable {d} {V W : ℝ → S → ℝ} {t : ℝ}
lemma x_nonneg (r : ∀ i, V t i = p.v i t + p.q.Q i (fun j => max 0 (V t j)))
    (h : 0 ≤ f d V t) (i : S) : 0 ≤ V t i := by
  have hx : stationaryX d V t i ≤ t :=
    (Finset.le_sup' (stationaryX d V t) (Finset.mem_univ i)).trans (sub_nonneg.mp h)
  by_contra! neg
  have lt : t < d.a i := by
    have nn : 0 ≤ p.q.Q i (fun j => max 0 (V t j)) :=
      mul_nonneg p.q.pos.le (Finset.sum_nonneg fun j _ =>
        mul_nonneg (p.q.nn i j) (le_max_left _ _))
    have nv : p.v i t < 0 := (le_add_of_nonneg_right nn).trans_lt ((r i).symm.trans_lt neg)
    by_contra! ge
    rcases ge.eq_or_lt with e|lt
    · exact nv.ne ((congrArg (p.v i) e).symm.trans (d.left i))
    exact nv.asymm ((d.left i).symm.trans_lt ((p.good i).mv _ _ lt nv.le))
  exact (not_lt.mpr hx) ((lt_min lt (by linarith only [neg])).trans_le (le_max_right _ _))

lemma y_nonneg (r : ∀ i, W t i = p.w i t + p.q.Q i (fun j => max 0 (W t j)))
    (h : 0 ≤ g d W t) (i : S) : 0 ≤ W t i := by
  have hy : t ≤ stationaryY d W t i :=
    (sub_nonneg.mp h).trans (Finset.inf'_le (stationaryY d W t) (Finset.mem_univ i))
  by_contra! neg
  have lt : d.b i < t := by
    have nn : 0 ≤ p.q.Q i (fun j => max 0 (W t j)) :=
      mul_nonneg p.q.pos.le (Finset.sum_nonneg fun j _ =>
        mul_nonneg (p.q.nn i j) (le_max_left _ _))
    have nv : p.w i t < 0 := (le_add_of_nonneg_right nn).trans_lt ((r i).symm.trans_lt neg)
    by_contra! ge
    rcases ge.eq_or_lt with e|lt
    · exact nv.ne ((congrArg (p.w i) e).trans (d.right i))
    exact nv.asymm ((d.right i).symm.trans_lt ((p.good i).mw _ _ lt nv.le))
  exact (not_lt.mpr hy) (max_lt lt ((min_le_right _ _).trans_lt (by linarith only [neg])))

lemma x_zero (lt : d.lo < t) (eq : f d V t = 0) (pos : ∀ i, 0 ≤ V t i) :
    ∃ i, V t i = 0 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (stationaryX d V t)
  have he : t = stationaryX d V t i := (sub_eq_zero.mp eq).trans hi
  refine ⟨i,le_antisymm (le_of_not_gt ?_) (pos i)⟩
  intro hp
  exact he.symm.not_lt (max_lt lt ((min_le_right _ _).trans_lt (by linarith only [hp])))

lemma y_zero (lt : t < d.hi) (eq : g d W t = 0) (pos : ∀ i, 0 ≤ W t i) :
    ∃ i, W t i = 0 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (stationaryY d W t)
  have he : t = stationaryY d W t i := (sub_eq_zero.mp eq).symm.trans hi
  refine ⟨i,le_antisymm (le_of_not_gt ?_) (pos i)⟩
  intro hp
  exact he.not_lt ((lt_min lt (by linarith only [hp])).trans_le (le_max_right _ _))

theorem scalar_signs (d : Box p) (hn : ¬ConstantInterval p) (V W : ℝ → S → ℝ)
    (cv : ∀ i, Continuous (fun t => V t i)) (cw : ∀ i, Continuous (fun t => W t i))
    (rv : ∀ t ∈ Icc d.lo d.hi, ∀ i, V t i = p.v i t + p.q.Q i (fun j => max 0 (V t j)))
    (rw : ∀ t ∈ Icc d.lo d.hi, ∀ i, W t i = p.w i t + p.q.Q i (fun j => max 0 (W t j))) :
    Continuous (f d V) ∧ Continuous (g d W) ∧ f d V d.lo < 0 ∧ 0 < g d W d.lo ∧
    g d W d.hi < 0 ∧ (∀ t ∈ Icc d.lo d.hi, g d W t = 0 → f d V t ≠ 0) ∧
    (∀ a b, d.lo ≤ a → a < b → b ≤ d.hi → f d V a < 0 → 0 < f d V b → g d W b = 0 →
      (∀ k ∈ Ioo a b, 0 < g d W k) → False) := by
  have cf : Continuous (f d V) := continuous_id.sub (Continuous.finset_sup'_apply _
    (fun i _ => (clamp_continuous _ _).comp (continuous_id.sub (cv i))))
  have cg : Continuous (g d W) := (Continuous.finset_inf'_apply _
    (fun i _ => (clamp_continuous _ _).comp (continuous_id.add (cw i)))).sub continuous_id
  obtain ⟨s⟩ := ‹Nonempty S›
  have fl : f d V d.lo < 0 := by
    have r := rv d.lo ⟨le_rfl,d.span.le⟩
    have lt := (d.cropped_bound _ _ r (fun i => d.vx i d.lo) s).trans_lt (d.shortX s)
    exact lt_of_not_ge fun h => not_le.mpr lt (x_nonneg r h s)
  have gu : g d W d.hi < 0 := by
    have r := rw d.hi ⟨d.span.le,le_rfl⟩
    have lt := (d.cropped_bound _ _ r (fun i => d.wy i d.hi) s).trans_lt (d.shortY s)
    exact lt_of_not_ge fun h => not_le.mpr lt (y_nonneg r h s)
  have gl : 0 < g d W d.lo := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (stationaryY d W d.lo)
    apply sub_pos.mpr
    rw [hi]
    exact ((d.order i).1.trans (d.order i).2.1).trans_le (le_max_left _ _)
  have bad (l u : ℝ) (hl : d.lo ≤ l) (hu : u ≤ d.hi) (lu : l ≤ u)
      (x : ∀ k ∈ Icc l u, 0 ≤ f d V k) (y : ∀ k ∈ Icc l u, 0 ≤ g d W k)
      (lx : f d V l = 0) (uy : g d W u = 0) : False := by
    have sub := Icc_subset_Icc hl hu
    have xx (k) (hk : k ∈ Icc l u) := x_nonneg (rv k (sub hk)) (x k hk)
    have yy (k) (hk : k ∈ Icc l u) := y_nonneg (rw k (sub hk)) (y k hk)
    have xl := x_zero (hl.lt_of_ne (fun e => fl.ne ((congrArg (f d V) e).trans lx)))
      lx (xx _ ⟨le_rfl,lu⟩)
    have yu := y_zero (hu.lt_of_ne (fun e => gu.ne ((congrArg (g d W) e.symm).trans uy)))
      uy (yy _ ⟨lu,le_rfl⟩)
    refine hn ⟨l,u,fun i k => V k i,fun i k => W k i,lu,?_,?_,
      fun i k hk => xx k hk i,fun i k hk => yy k hk i,xl,yu⟩
    · intro i k hk
      simpa only [fun j => max_eq_right (xx k hk j)] using rv k (sub hk) i
    · intro i k hk
      simpa only [fun j => max_eq_right (yy k hk j)] using rw k (sub hk) i
  refine ⟨cf,cg,fl,gl,gu,?_,?_⟩
  · intro t ht gy fx
    apply bad t t ht.1 ht.2 le_rfl _ _ fx gy
    · intro k hk; rw [le_antisymm hk.2 hk.1,fx]
    · intro k hk; rw [le_antisymm hk.2 hk.1,gy]
  · intro a b ha ab hb fa fb gb gy
    obtain ⟨l,al,lb,eq,px⟩ := Index.lastCross cf ab fa fb
    apply bad l b (ha.trans al.le) hb lb.le px _ eq gb
    intro k hk
    rcases hk.2.eq_or_lt with e|lt
    · exact (e.symm ▸ gb.ge)
    exact (gy k ⟨al.trans_le hk.1,lt⟩).le

end MarkovEquilibrium.Revision.Central.Box
