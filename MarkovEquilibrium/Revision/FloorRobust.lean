import MarkovEquilibrium.Revision.Intervals
import MarkovEquilibrium.TwoRobust

/-! Remark 1. Joint continuity of the static sharing rule, and
persistence of both strict floor inequalities (18) on a compact interval
under continuous perturbations of the primitives. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Floor
open Model TwoPath Filter Set Real
open scoped Topology
variable {X S : Type*} [TopologicalSpace X] [Fintype S]
variable {D : X → Economy Bool S} (h : ContinuousData D)
include h

theorem resources (s : S) : Continuous (fun x => (econ (D x)).E s) :=
  continuous_finset_sum Finset.univ fun i _ => (h.floor i s).add (h.pledgeable i s)

theorem inverse_cont (s : S) (z : X × ℝ) (a : ℝ) (ha : a < (econ (D z.1)).E s) :
    ContinuousAt (fun y : X × ℝ => (econ (D y.1)).κ s a) z := by
  have c := ((h.taste false s).div (h.taste true s)
    (fun x => ((D x).taste_pos true s).ne')).log
      (fun x => (div_pos ((D x).taste_pos false s) ((D x).taste_pos true s)).ne')
  exact ((((h.gamma false).comp continuous_fst).continuousAt.mul continuousAt_const).sub
    (((h.gamma true).comp continuous_fst).continuousAt.mul
      ((((resources h s).comp continuous_fst).continuousAt.sub continuousAt_const).log
        (sub_pos.mpr ha).ne'))).sub (c.comp continuous_fst).continuousAt

theorem joint₁ (s : S) :
    Continuous (fun z : X × ℝ => (econ (D z.1)).c₁ s z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  let d := econ (D z.1)
  have mem := d.mem s z.2
  have c := ((resources h s).comp (continuous_fst (Y := ℝ))).continuousAt (x := z)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    change a < d.c₁ s z.2 at ha
    obtain ⟨t,ht,lt⟩ := exists_between (max_lt ha mem.1)
    have tm : t ∈ Ioo (0:ℝ) (d.E s) := ⟨(le_max_right _ _).trans_lt ht,lt.trans mem.2⟩
    have e := (d.strict_κ s tm mem lt).trans_eq (d.κ_c s z.2)
    filter_upwards [(inverse_cont h s z t tm.2).eventually_lt continuous_snd.continuousAt e,
      c.eventually (Ioi_mem_nhds tm.2)] with y he hy
    let d' := econ (D y.1)
    have hh := d'.strict_c s (show d'.κ s t < y.2 from he)
    rw [d'.c_κ s ⟨tm.1,hy⟩] at hh
    exact ((le_max_left _ _).trans_lt ht).trans hh
  · intro a ha
    change d.c₁ s z.2 < a at ha
    obtain ⟨t,lt,ht⟩ := exists_between (lt_min ha mem.2)
    have tm : t ∈ Ioo (0:ℝ) (d.E s) := ⟨mem.1.trans lt,ht.trans_le (min_le_right _ _)⟩
    have e := (d.κ_c s z.2).symm.trans_lt (d.strict_κ s mem tm lt)
    filter_upwards [continuous_snd.continuousAt.eventually_lt (inverse_cont h s z t tm.2) e,
      c.eventually (Ioi_mem_nhds tm.2)] with y he hy
    let d' := econ (D y.1)
    have hh := d'.strict_c s (show y.2 < d'.κ s t from he)
    rw [d'.c_κ s ⟨tm.1,hy⟩] at hh
    exact hh.trans (ht.trans_le (min_le_left _ _))

theorem joint₂ (s : S) :
    Continuous (fun z : X × ℝ => (econ (D z.1)).c₂ s z.2) :=
  ((resources h s).comp continuous_fst).sub (joint₁ h s)

theorem determinant (s : S) :
    Continuous (fun z : X × ℝ => (econ (D z.1)).D s z.2) ∧
    Continuous (fun z : X × ℝ => (econ (D z.1)).χ s z.2) := by
  have a := ((h.gamma false).comp continuous_fst).mul (joint₂ h s)
  have b := ((h.gamma true).comp continuous_fst).mul (joint₁ h s)
  exact ⟨((joint₁ h s).mul (joint₂ h s)).div (a.add b)
    (fun z => ((econ (D z.1)).denom_pos s z.2).ne'),a.div (a.add b)
    (fun z => ((econ (D z.1)).denom_pos s z.2).ne')⟩

set_option maxHeartbeats 1000000 in
theorem signs_open {l u : ℝ} (lu : l ≤ u) {η : ℝ → ℝ} (cη : ContinuousOn η (Icc l u)) :
    IsOpen {x | (econ (D x)).FloorSigns (Icc l u) η} := by
  let q := η ∘ TwoAcyclic.clamp l u
  have cq : Continuous q := cη.comp_continuous (TwoAcyclic.clamp_continuous l u)
    (TwoAcyclic.clamp_mem lu)
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change (econ (D x)).FloorSigns (Icc l u) η at hx
  have hh : ∀ᶠ y in 𝓝 x, ∀ k ∈ Icc l u, ∀ s,
      0 < (econ (D y)).D s k + (q k-(econ (D y)).χ s k) *
        ((econ (D y)).c₁ s k-(econ (D y)).e₁ s) ∧
      0 < (econ (D y)).D s k - (q k-(econ (D y)).χ s k) *
        ((econ (D y)).c₂ s k-(econ (D y)).e₂ s) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro k hk
    apply eventually_all.mpr
    intro s
    obtain ⟨a,b⟩ := determinant h s
    have e := (cq.comp continuous_snd).sub b
    have c := a.add (e.mul ((joint₁ h s).sub ((h.floor false s).comp continuous_fst)))
    have d := a.sub (e.mul ((joint₂ h s).sub ((h.floor true s).comp continuous_fst)))
    have hq : q k = η k := congrArg η (TwoAcyclic.clamp_fixed hk)
    have hs := hx s k hk
    rw [← hq] at hs
    exact ((isOpen_lt continuous_const c).eventually_mem (x := (x,k)) hs.1).and
      ((isOpen_lt continuous_const d).eventually_mem (x := (x,k)) hs.2)
  exact hh.mono fun y hy s k hk => by
    simpa only [q,Function.comp_apply,TwoAcyclic.clamp_fixed hk] using hy k hk s

end MarkovEquilibrium.Revision.Floor
