import MarkovEquilibrium.Revision.CentralReduction
/-! An augmented endpoint correction. The new coordinate t equals
the largest lower endpoint at a fixed point. For t below every upper
endpoint the correction depends on t alone. -/
noncomputable section
open Set Classical
namespace MarkovEquilibrium.Revision.Central.Box
open Sweep TwoAcyclic
variable {S : Type*} [Fintype S] [Nonempty S] {p : Problem S} (d : Box p)
abbrev Aug := d.Guess × ↥(Icc d.lo d.hi)
variable {d}
def AA (z : d.Aug) (i : S) := max (min z.2.val (δ z.1)) (min z.2.val (x z.1 i))
def BB (z : d.Aug) (i : S) := min z.2.val (y z.1 i)

lemma lr (z : d.Aug) (i : S) :
    d.lo ≤ AA z i ∧ AA z i ≤ BB z i ∧ BB z i ≤ d.hi := by
  have xy := (xmem z.1 i).2.trans ((d.order i).2.1.le.trans (ymem z.1 i).1)
  exact ⟨(le_min z.2.property.1 (xmem z.1 i).1).trans (le_max_right _ _),
    max_le (min_le_min le_rfl (yle z.1 i)) (min_le_min le_rfl xy),
    (min_le_right _ _).trans (ymem z.1 i).2⟩

lemma cl (i : S) : Continuous (fun z : d.Aug => AA z i) := by
  have ct : Continuous (fun z : d.Aug => z.2.val) := continuous_subtype_val.comp continuous_snd
  exact (ct.min (cb.comp continuous_fst)).max (ct.min ((cx i).comp continuous_fst))
omit [Nonempty S] in
lemma cr (i : S) : Continuous (fun z : d.Aug => BB z i) := by
  have ct : Continuous (fun z : d.Aug => z.2.val) := continuous_subtype_val.comp continuous_snd
  exact ct.min ((cy i).comp continuous_fst)

structure AugSys (d : Box p) where
  V : d.Aug → S → ℝ → ℝ
  W : d.Aug → S → ℝ → ℝ
  cv : ∀ i, Continuous fun z : d.Aug × ℝ => V z.1 i z.2
  cw : ∀ i, Continuous fun z : d.Aug × ℝ => W z.1 i z.2
  rv : ∀ z i k, V z i k = p.v i k + p.q.Q i
    (fun j => max 0 (V z j (clamp (AA z j) (BB z j) k)))
  rw : ∀ z i k, W z i k = p.w i k + p.q.Q i
    (fun j => max 0 (W z j (clamp (AA z j) (BB z j) k)))

theorem augSys (d : Box p) : Nonempty d.AugSys := by
  obtain ⟨V,hv,rv⟩ := clipped p.q AA BB cl cr (lr (d := d)) p.v (fun i => (p.good i).cv)
  obtain ⟨W,hw,rw⟩ := clipped p.q AA BB cl cr (lr (d := d)) p.w (fun i => (p.good i).cw)
  exact ⟨V,W,hv,hw,rv,rw⟩

namespace AugSys
variable (c : d.AugSys)

def update (z : d.Aug) (s : S × Bool) := if s.2 then
  clamp (d.b s.1) d.hi (BB z s.1 + c.W z s.1 (BB z s.1))
  else clamp d.lo (d.a s.1) (AA z s.1 - c.V z s.1 (AA z s.1))

lemma mem (z : d.Aug) : c.update z ∈ d.space := by
  constructor <;> rintro ⟨i,b⟩ <;> cases b
  · exact (clamp_mem (d.order i).1.le _).1
  · exact (clamp_mem (d.order i).2.2.le _).1
  · exact (clamp_mem (d.order i).1.le _).2
  · exact (clamp_mem (d.order i).2.2.le _).2

def next (z : d.Aug) : d.Guess := ⟨c.update z,c.mem z⟩
lemma cont : Continuous c.next := by
  apply Continuous.subtype_mk
  apply continuous_pi
  rintro ⟨i,b⟩
  cases b
  · exact (clamp_continuous _ _).comp ((cl i).sub
      ((c.cv i).comp (continuous_id.prodMk (cl i))))
  · exact (clamp_continuous _ _).comp ((cr i).add
      ((c.cw i).comp (continuous_id.prodMk (cr i))))

variable {c} {z : d.Aug}
theorem separated (fix : c.next z = z.1) (time : z.2.val = α z.1)
    (sep : δ z.1 < z.2.val) :
    Separate p (δ z.1) z.2.val (AA z) (BB z) (c.V z) (c.W z) := by
  obtain ⟨i,hi⟩ := top z.1
  obtain ⟨j,hj⟩ := bottom z.1
  have he s : AA z s = max (δ z.1) (x z.1 s) := by
    rw [AA,min_eq_right sep.le,min_eq_right ((xle z.1 s).trans_eq time.symm)]
  have hl := (d.order j).1.trans ((d.order j).2.1.trans_le ((ymem z.1 j).1.trans_eq hj))
  have hu := ((time.trans hi.symm).trans_le (xmem z.1 i).2).trans_lt
    ((d.order i).2.1.trans (d.order i).2.2)
  have ex (s : S) : clamp d.lo (d.a s) (AA z s - c.V z s (AA z s)) = x z.1 s :=
    congrArg (fun z : d.Guess => x z s) fix
  have ey (s : S) : clamp (d.b s) d.hi (BB z s + c.W z s (BB z s)) = y z.1 s :=
    congrArg (fun z : d.Guess => y z s) fix
  have px (s : S) : 0 ≤ c.V z s (AA z s) := by
    by_contra! h
    have le : x z.1 s ≤ AA z s := by rw [he]; exact le_max_right _ _
    have e := clamp_down (d.order s).1.le ((ex s).trans_lt (by linarith))
    have e' := (e.symm.trans (ex s)).trans_le le
    have neq : p.v s (AA z s) < 0 := by
      have hh := c.rv z s (AA z s)
      exact lt_of_le_of_lt ((le_add_of_nonneg_right
        (mul_nonneg p.q.pos.le (Finset.sum_nonneg fun j _ =>
          mul_nonneg (p.q.nn s j) (le_max_left _ _)))).trans_eq hh.symm) h
    rcases e'.eq_or_lt with ee|ee
    · rw [← ee,d.left s] at neq; exact lt_irrefl _ neq
    linarith only [(p.good s).mv _ _ ee neq.le,d.left s,neq]
  have py (s : S) : 0 ≤ c.W z s (BB z s) := by
    by_contra! h
    have hu' : BB z s + c.W z s (BB z s) < y z.1 s :=
      (add_lt_of_neg_right _ h).trans_le (min_le_right _ _)
    have e := clamp_up (hu'.trans_eq (ey s).symm)
    have le : BB z s ≤ d.b s := (min_le_right _ _).trans_eq ((ey s).symm.trans e)
    have neq : p.w s (BB z s) < 0 := by
      have hh := c.rw z s (BB z s)
      exact lt_of_le_of_lt ((le_add_of_nonneg_right
        (mul_nonneg p.q.pos.le (Finset.sum_nonneg fun j _ =>
          mul_nonneg (p.q.nn s j) (le_max_left _ _)))).trans_eq hh.symm) h
    rcases le.eq_or_lt with e'|e'
    · rw [e',d.right s] at neq; exact lt_irrefl _ neq
    linarith only [(p.good s).mw _ _ e' neq.le,d.right s,neq]
  refine ⟨sep,fun s => ⟨by rw [he]; exact le_max_left _ _,(lr z s).2.1,min_le_left _ _⟩,
    ⟨i,by rw [he,hi,← time,max_eq_right sep.le]⟩,
    ⟨j,by rw [BB,hj,min_eq_right sep.le]⟩,fun s k _ => c.rv z s k,
    fun s k _ => c.rw z s k,px,py,?_,?_⟩
  · intro s h
    refine le_antisymm ?_ (px s)
    apply le_of_not_gt; intro hh
    have he' := he s
    rw [he'] at h
    have hx := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
    rw [max_eq_right hx.le] at he'
    have lt : AA z s - c.V z s (AA z s) < x z.1 s := by linarith
    exact (hl.trans hx).ne ((clamp_up (lt.trans_eq (ex s).symm)).symm.trans (ex s))
  · intro s h
    refine le_antisymm ?_ (py s)
    apply le_of_not_gt; intro hh
    have hy := (min_lt_iff.mp h).resolve_left (lt_irrefl _)
    have he' : BB z s = y z.1 s := min_eq_right hy.le
    have lt : y z.1 s < BB z s + c.W z s (BB z s) := by linarith
    exact (hy.trans hu).ne ((ey s).symm.trans
      (clamp_down (d.order s).2.2.le ((ey s).trans_lt lt)))

end AugSys
end MarkovEquilibrium.Revision.Central.Box
