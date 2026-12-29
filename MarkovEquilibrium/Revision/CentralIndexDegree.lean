import MarkovEquilibrium.Revision.CentralIndexMap
import MarkovEquilibrium.Revision.CentralIndexStationary
import MarkovEquilibrium.Revision.JumpIndex
import MarkovEquilibrium.Revision.JumpSigns
/-! Appendix C.2. The extended correction has total degree one. If
Step 2 never applied, the signed count obtained after the scalar
reduction would be nonpositive. This proves Lemma 12. -/
noncomputable section
open Set Classical
namespace MarkovEquilibrium.Revision.Central
open Sweep TwoAcyclic Index
variable {S : Type*} [Fintype S] [Nonempty S] {p : Problem S}

namespace Box
variable (d : Box p)

omit [Nonempty S] in
lemma global (z : d.Guess) (i : S × Bool) : z.val i ∈ Icc d.lo d.hi := by
  rcases i with ⟨i,b⟩
  cases b
  · exact ⟨(xmem z i).1,(xmem z i).2.trans ((d.order i).2.1.le.trans (d.order i).2.2.le)⟩
  · exact ⟨(d.order i).1.le.trans ((d.order i).2.1.le.trans (ymem z i).1),(ymem z i).2⟩

def project (z : S × Bool → ℝ) : d.Guess :=
  ⟨fun i => clamp (d.lower i) (d.upper i) (z i),
    fun i => (clamp_mem (d.ordered i) _).1,fun i => (clamp_mem (d.ordered i) _).2⟩
omit [Nonempty S] in
lemma cp : Continuous d.project := (continuous_pi (fun i =>
  (clamp_continuous _ _).comp (continuous_apply i))).subtype_mk _
omit [Nonempty S] in
lemma retraction (z : d.Guess) : d.project z.val = z :=
  Subtype.ext (funext fun i => clamp_fixed ⟨z.property.1 i,z.property.2 i⟩)

namespace AugSys
variable {d} (c : d.AugSys)
abbrev Args (S : Type*) := Space (S × Bool)

def clock (z : Args S) : ↥(Icc d.lo d.hi) :=
  ⟨time d.lo d.hi z,clamp_mem d.span.le _⟩
lemma clock_cont : Continuous (clock (d := d)) :=
  ((clamp_continuous _ _).comp (continuous_apply none)).subtype_mk _

def base (z : Args S) : d.Guess := c.next (d.slice (time d.lo d.hi z))
lemma base_cont : Continuous c.base :=
  c.cont.comp (d.slice_cont.comp ((clamp_continuous _ _).comp (continuous_apply none)))

def point (z : Args S) : d.Aug :=
  (d.project (fun i => z (some i) + (c.base z).val i),clock z)

lemma point_cont : Continuous c.point := by
  have h : Continuous (fun z : Args S => fun i => z (some i)) :=
    continuous_pi (fun i => continuous_apply _)
  exact (d.cp.comp (h.add (continuous_subtype_val.comp c.base_cont))).prodMk clock_cont

def delta (z : Args S) := δ (c.point z).1 - (c.point z).2.val

def change (z : Args S) (i : S × Bool) :=
  (c.next (c.point z)).val i - (c.base z).val i

lemma change_bd : ∃ b : ℝ, ∀ z i, |c.change z i| ≤ b := by
  refine ⟨d.hi-d.lo,fun z i => ?_⟩
  unfold change
  have a := d.global (c.next (c.point z)) i
  have b := d.global (c.base z) i
  rw [abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

lemma zero_arg (z : Args S) (hz : ∀ i, z (some i) = 0) :
    (c.point z).1 = c.base z := by
  change d.project _ = _
  simp only [hz,zero_add]
  exact d.retraction _

lemma base_y (z : Args S) (i : S) :
    y (c.base z) i = stationaryY d c.Y (time d.lo d.hi z) i := by
  let t := time d.lo d.hi z
  have h := (c.corner _ (d.slice_gap t)).2 i
  have e : (d.slice t).2.val = t := clamp_fixed (clamp_mem d.span.le _)
  rw [e] at h
  exact h

def reduction : Reduction (S × Bool) d.lo d.hi (d.f c.X) (d.g c.Y) where
  F := c.change
  R := fun z => α (c.next (c.point z))
  D := c.delta
  cF := (continuous_subtype_val.comp (c.cont.comp c.point_cont)).sub
    (continuous_subtype_val.comp c.base_cont)
  cR := ca.comp (c.cont.comp c.point_cont)
  cD := (cb.comp (continuous_fst.comp c.point_cont)).sub
    (continuous_subtype_val.comp (continuous_snd.comp c.point_cont))
  bd := c.change_bd
  mem := by
    intro z
    obtain ⟨i,hi⟩ := top (c.next (c.point z))
    rw [← hi]
    exact d.global _ (i,false)
  collapse := by
    intro z h
    have he := sub_nonneg.mp h
    constructor
    · have hb : c.next (c.point z) = c.base z := c.collapse _ he
      funext i
      simp only [change,hb,sub_self,Pi.zero_apply]
    · have hx : x (c.next (c.point z)) = stationaryX d c.X (time d.lo d.hi z) :=
        funext (c.corner _ he).1
      unfold α f
      rw [hx]
  center := by
    intro z hz
    have hy : y (c.base z) = stationaryY d c.Y (time d.lo d.hi z) := funext (c.base_y z)
    unfold delta δ g
    rw [c.zero_arg z hz,hy]
    rfl

theorem step4 (hn : ¬ConstantInterval p) :
    ∃ z : d.Aug, c.next z = z.1 ∧ z.2.val = α z.1 ∧ δ z.1 < z.2.val := by
  obtain ⟨cf,cg,fl,gl,gu,apart,avoid⟩ := d.scalar_signs hn c.X c.Y c.cx c.cy c.rx c.ry
  by_contra noneFound
  have no (z : Args S) (hd : c.reduction.D z < 0) (hr : c.reduction.R z = z none)
      (hf : ∀ i, c.reduction.F z i = z (some i)) : False := by
    let w := c.next (c.point z)
    have e (i : S × Bool) : z (some i) + (c.base z).val i = w.val i :=
      (sub_eq_iff_eq_add.mp (show w.val i - (c.base z).val i = z (some i) from hf i)).symm
    have eq : (c.point z).1 = w := by
      change d.project (fun i => z (some i) + (c.base z).val i) = _
      rw [funext e,d.retraction]
    have tm : (c.point z).2.val = α (c.point z).1 := by
      have mem : z none ∈ Icc d.lo d.hi := hr ▸ c.reduction.mem z
      rw [eq]
      exact (clamp_fixed mem).trans hr.symm
    exact noneFound ⟨c.point z,eq.symm,tm,sub_neg.mp hd⟩
  obtain ⟨F,hF,b,localForm⟩ := reduced c.reduction cf cg d.span fl gl gu apart avoid no
  exact obstruction F hF b localForm

end AugSys
end Box

theorem lemma12 (hs : Fintype.card S ≤ 3) (p : Problem S) : ExistsMiddle p := by
  by_cases hn : ConstantInterval p
  · exact lemma12_I hn
  obtain ⟨d⟩ := box p
  obtain ⟨c⟩ := d.augSys
  obtain ⟨z,hz,ht,hs'⟩ := c.step4 hn
  exact lemma12_II hs (Box.AugSys.separated hz ht hs')

end MarkovEquilibrium.Revision.Central
