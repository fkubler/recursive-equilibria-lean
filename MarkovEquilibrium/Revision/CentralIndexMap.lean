import MarkovEquilibrium.Revision.CentralIndexScalar
import MarkovEquilibrium.Revision.Central
/-! Scalar reduction. In translated coordinates the correction vanishes
in the overlapping region except in a single coordinate. A cutoff
keeps the correction unchanged throughout the separated region. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Central.Index
open Set Filter Classical TwoAcyclic
open scoped Topology
variable {I : Type*} [Fintype I]
abbrev Space (I : Type*) := Option I → ℝ
def time (l u : ℝ) (z : Space I) := clamp l u (z none)

structure Reduction (I : Type*) (l u : ℝ) (f g : ℝ → ℝ) where
  F : Space I → I → ℝ
  R : Space I → ℝ
  D : Space I → ℝ
  cF : Continuous F
  cR : Continuous R
  cD : Continuous D
  bd : ∃ b : ℝ, ∀ z i, |F z i| ≤ b
  mem : ∀ z, R z ∈ Icc l u
  collapse : ∀ z, 0 ≤ D z → F z = 0 ∧ time l u z - R z = f (time l u z)
  center : ∀ z, (∀ i, z (some i) = 0) → D z = g (time l u z)

lemma cutoff {X : Type*} [TopologicalSpace X] [NormalSpace X] {D P : X → ℝ}
    (cD : Continuous D) (cP : Continuous P) {C : Set X} (cc : IsClosed C)
    (apart : ∀ z ∈ C, D z = 0 → 0 < P z) :
    ∃ w : X → ℝ, Continuous w ∧ (∀ z, w z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, D z ≤ 0 → w z = 0) ∧
      ∀ z ∈ C, 0 ≤ D z → P z ≤ 0 → ∀ᶠ y in 𝓝 z, w y = 1 := by
  have dis : Disjoint {z | D z ≤ 0} (C ∩ {z | 0 ≤ D z} ∩ {z | P z ≤ 0}) :=
    disjoint_left.mpr fun z h k => not_lt.mpr k.2 (apart z k.1.1 (le_antisymm h k.1.2))
  obtain ⟨w,h0,h1,hw⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_le cD continuous_const)
    ((cc.inter (isClosed_le continuous_const cD)).inter (isClosed_le cP continuous_const)) dis
  refine ⟨fun z => min 1 (2*w z),continuous_const.min (continuous_const.mul w.continuous),
    fun z => ⟨le_min zero_le_one (mul_nonneg (by norm_num) (hw z).1),min_le_left _ _⟩,
    fun z hz => by dsimp only; rw [show w z = 0 from h0 hz]; norm_num,?_⟩
  intro z hz hd hp
  have hh : w z = 1 := h1 ⟨⟨hz,hd⟩,hp⟩
  filter_upwards [w.continuous.continuousAt.eventually
    (Ioi_mem_nhds (show 1/2 < w z by rw [hh]; norm_num))] with y hy
  exact min_eq_left (by linarith [mem_Ioi.mp hy])

variable {l u : ℝ} {f g : ℝ → ℝ} (q : Reduction I l u f g)
lemma average {w a b : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    |(1-w)*a+w*b| ≤ max |a| |b| := by
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hw.2),abs_of_nonneg hw.1]
  have h := mul_le_mul_of_nonneg_left (le_max_left |a| |b|) (sub_nonneg.mpr hw.2)
  have k := mul_le_mul_of_nonneg_left (le_max_right |a| |b|) hw.1
  linarith

lemma reduced (cf : Continuous f) (cg : Continuous g)
    (lu : l < u) (fl : f l < 0) (gl : 0 < g l) (gu : g u < 0)
    (apart : ∀ t ∈ Icc l u, g t = 0 → f t ≠ 0)
    (avoid : ∀ a b, l ≤ a → a < b → b ≤ u → f a < 0 → 0 < f b → g b = 0 →
      (∀ k ∈ Ioo a b, 0 < g k) → False)
    (no : ∀ z, q.D z < 0 → q.R z = z none → (∀ i, q.F z i = z (some i)) → False) :
    ∃ F : Space I → Space I, Continuous F ∧ (∃ b : ℝ, ∀ z i, |F z i| ≤ b) ∧
      ∀ z, F z = z → ∀ᶠ y in 𝓝 z, F y none = 2*y none - z none ∧ ∀ i, F y (some i) = 0 := by
  obtain ⟨φ,cφ,φl,φg,form⟩ := labels cf cg lu fl gl gu apart avoid
  let t : Space I → ℝ := time l u
  have ct : Continuous t := (clamp_continuous _ _).comp (continuous_apply _)
  have tm (z : Space I) : t z ∈ Icc l u := clamp_mem lu.le _
  let C := {z : Space I | (fun i => z (some i)) = (0 : I → ℝ)}
  have hc : IsClosed C := isClosed_eq (continuous_pi (fun i => continuous_apply _)) continuous_const
  have onC (z : Space I) (hz : z ∈ C) : q.D z = g (t z) := q.center z (congrFun hz)
  obtain ⟨w,cw,hw,w0,w1⟩ := cutoff q.cD ((cφ.comp ct).mul (cf.comp ct)) hc
    (fun z hz e => φg (t z) (tm z) ((onC z hz).symm.trans e))
  let h := fun z => (1-w z)*q.R z + w z*(t z - φ (t z))
  let F := fun (z : Space I) (i : Option I) => i.elim (h z) (q.F z)
  refine ⟨F,?_,?_,?_⟩
  · apply continuous_pi
    intro i
    cases i with
    | none => exact ((continuous_const.sub cw).mul q.cR).add (cw.mul (ct.sub (cφ.comp ct)))
    | some i => exact (continuous_apply i).comp q.cF
  · obtain ⟨b,hb⟩ := q.bd
    obtain ⟨a,ha⟩ := (isCompact_Icc (a := l) (b := u)).bddAbove_image
      ((continuous_id.sub cφ).abs.continuousOn)
    refine ⟨max b (max (max |l| |u|) a),fun z i => ?_⟩
    cases i with
    | some i => exact (hb z i).trans (le_max_left _ _)
    | none =>
      apply le_trans _ (le_max_right _ _)
      apply le_trans (average (hw z))
      apply max_le_max _ (ha (mem_image_of_mem _ (tm z)))
      have hm := q.mem z
      rw [abs_le]
      constructor
      · linarith [neg_le_abs l,le_max_left |l| |u|,hm.1]
      · exact hm.2.trans ((le_abs_self _).trans (le_max_right _ _))
  intro z hz
  have eh : h z = z none := congrFun hz none
  have ef (i : I) : q.F z i = z (some i) := congrFun hz (some i)
  have hd : 0 ≤ q.D z := by
    apply le_of_not_gt
    intro hd
    have e := w0 z hd.le
    simp only [h,e,sub_zero,one_mul,zero_mul,add_zero] at eh
    exact no z hd eh ef
  obtain ⟨zero,er⟩ := q.collapse z hd
  change t z - q.R z = f (t z) at er
  have hz' : z ∈ C := funext fun i => (ef i).symm.trans (congrFun zero i)
  have eg := onC z hz'
  have hgl : 0 ≤ g (t z) := hd.trans_eq eg
  have tu : t z < u := (tm z).2.lt_of_ne (fun e => by rw [e] at hgl; exact not_lt.mpr hgl gu)
  have hzU : z none < u := by
    apply lt_of_not_ge
    intro e
    exact tu.ne (by simp only [t,time,clamp,min_eq_left e,max_eq_right lu.le])
  have hzL : l < z none := by
    apply lt_of_not_ge
    intro e
    have ht : t z = l := max_eq_left ((min_le_right _ _).trans e)
    rw [ht] at er
    unfold h at eh
    rw [ht] at eh
    have ha : 0 < q.R z - l := by linarith
    rcases (hw z).1.eq_or_lt with e'|e'
    · rw [← e'] at eh; linarith
    linarith only [e,eh,mul_nonneg (sub_nonneg.mpr (hw z).2) ha.le,
      mul_pos e' (neg_pos.mpr φl)]
  have ht : t z = z none := clamp_fixed ⟨hzL.le,hzU.le⟩
  unfold h at eh
  have mix : (1-w z)*f (t z)+w z*φ (t z) = 0 := by
    have e := congrArg (fun y => (1-w z)*y) er
    dsimp only at e
    linarith only [eh,ht,e]
  have hp : φ (t z) * f (t z) ≤ 0 := by
    apply le_of_not_gt
    intro hpos
    rcases mul_pos_iff.mp hpos with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      rcases (hw z).1.eq_or_lt with e|e
    · rw [← e] at mix; linarith
    · linarith only [mix,mul_pos e h1,mul_nonneg (sub_nonneg.mpr (hw z).2) h2.le]
    · rw [← e] at mix; linarith
    · linarith only [mix,mul_neg_of_pos_of_neg e h1,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hw z).2) h2.le]
  have h₁ := w1 z hz' hd hp
  have hd' := hd.lt_of_ne (fun e => not_lt.mpr hp (φg _ (tm z) (eg.symm.trans e.symm)))
  have hφ : φ (t z) = 0 := by
    rw [h₁.self_of_nhds] at mix
    simpa using mix
  filter_upwards [h₁,ct.continuousAt.eventually (form _ (tm z) (hd'.trans_eq eg) hφ),
    q.cD.continuousAt.eventually (Ioi_mem_nhds hd'),
    (continuous_apply none).continuousAt.eventually (Ioo_mem_nhds hzL hzU)]
    with y hy hyφ hyD hyt
  have ty : t y = y none := clamp_fixed ⟨hyt.1.le,hyt.2.le⟩
  have yeq : h y = 2*y none - z none := by
    unfold h
    rw [hy,hyφ,ht,ty]; ring
  exact ⟨yeq,fun i => congrFun (q.collapse y (le_of_lt hyD)).1 i⟩

end MarkovEquilibrium.Revision.Central.Index
