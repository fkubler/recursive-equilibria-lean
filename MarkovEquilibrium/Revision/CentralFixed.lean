import MarkovEquilibrium.Revision.CentralGuess
import MarkovEquilibrium.Revision.CentralCorrection
/-! The correction fixed point of Lemma 12 and implications (107). -/
noncomputable section
open Set Classical
namespace MarkovEquilibrium.Revision.Central.Box
open Sweep TwoAcyclic
variable {S : Type*} [Fintype S] [Nonempty S] {p : Problem S} (d : Box p)

structure System where
  V : d.Guess → S → ℝ → ℝ
  W : d.Guess → S → ℝ → ℝ
  cv : ∀ i, Continuous fun z : d.Guess × ℝ => V z.1 i z.2
  cw : ∀ i, Continuous fun z : d.Guess × ℝ => W z.1 i z.2
  rv : ∀ z i k, V z i k = p.v i k + p.q.Q i
    (fun j => max 0 (V z j (clamp (A z j) (B z j) k)))
  rw : ∀ z i k, W z i k = p.w i k + p.q.Q i
    (fun j => max 0 (W z j (clamp (A z j) (B z j) k)))

theorem system : Nonempty d.System := by
  obtain ⟨V,hv,rv⟩ := clipped p.q A B cA cB (ab (d := d)) p.v (fun i => (p.good i).cv)
  obtain ⟨W,hw,rw⟩ := clipped p.q A B cA cB (ab (d := d)) p.w (fun i => (p.good i).cw)
  exact ⟨V,W,hv,hw,rv,rw⟩

variable {d}
namespace System
variable (c : d.System)

def next (z : d.Guess) (s : S × Bool) := if s.2 then
  clamp (d.b s.1) d.hi (y z s.1 + c.W z s.1 (B z s.1))
  else clamp d.lo (d.a s.1) (x z s.1 - c.V z s.1 (A z s.1))

lemma mem (z : d.Guess) : c.next z ∈ d.space := by
  constructor <;> rintro ⟨i,b⟩ <;> cases b
  · exact (clamp_mem (d.order i).1.le _).1
  · exact (clamp_mem (d.order i).2.2.le _).1
  · exact (clamp_mem (d.order i).1.le _).2
  · exact (clamp_mem (d.order i).2.2.le _).2

lemma cont : Continuous c.next := by
  apply continuous_pi
  rintro ⟨i,b⟩
  cases b
  · exact (clamp_continuous _ _).comp ((cx i).sub
      ((c.cv i).comp (continuous_id.prodMk (cA i))))
  · exact (clamp_continuous _ _).comp ((cy i).add
      ((c.cw i).comp (continuous_id.prodMk (cB i))))

theorem fixed : ∃ z : d.Guess, c.next z = z.val := by
  let f : C(d.Guess,d.Guess) := ⟨fun z => ⟨c.next z,c.mem z⟩,c.cont.subtype_mk _⟩
  obtain ⟨z,hz⟩ := brouwer_fixed_point d.space (convex_Icc _ _) isCompact_Icc
    (nonempty_Icc.mpr d.ordered) f
  exact ⟨z,congrArg Subtype.val hz⟩

variable {c} {z : d.Guess}

theorem signs (fix : c.next z = z.val) (i : S) :
    (0 ≤ c.V z i (A z i) ∧ (d.lo < x z i → c.V z i (A z i) = 0)) ∧
    (0 ≤ c.W z i (B z i) ∧ (y z i < d.hi → c.W z i (B z i) = 0)) := by
  have ex : clamp d.lo (d.a i) (x z i - c.V z i (A z i)) = x z i := congrFun fix (i,false)
  have ey : clamp (d.b i) d.hi (y z i + c.W z i (B z i)) = y z i := congrFun fix (i,true)
  have px : 0 ≤ c.V z i (A z i) := by
    by_contra! h
    have e := clamp_down (d.order i).1.le (ex.trans_lt (by linarith))
    have le : d.a i ≤ A z i := (e.symm.trans ex).trans_le (le_max_right _ _)
    have neq : p.v i (A z i) < 0 := by
      have hh := c.rv z i (A z i)
      exact lt_of_le_of_lt ((le_add_of_nonneg_right
        (mul_nonneg p.q.pos.le (Finset.sum_nonneg fun j _ =>
          mul_nonneg (p.q.nn i j) (le_max_left _ _)))).trans_eq hh.symm) h
    rcases le.eq_or_lt with e'|e'
    · exact by rw [← e',d.left i] at neq; exact lt_irrefl _ neq
    linarith only [(p.good i).mv _ _ e' neq.le,d.left i,neq]
  have py : 0 ≤ c.W z i (B z i) := by
    by_contra! h
    have e := clamp_up ((show y z i + c.W z i (B z i) < y z i by linarith).trans_eq ey.symm)
    have le : B z i ≤ d.b i := (min_le_right _ _).trans_eq (ey.symm.trans e)
    have neq : p.w i (B z i) < 0 := by
      have hh := c.rw z i (B z i)
      exact lt_of_le_of_lt ((le_add_of_nonneg_right
        (mul_nonneg p.q.pos.le (Finset.sum_nonneg fun j _ =>
          mul_nonneg (p.q.nn i j) (le_max_left _ _)))).trans_eq hh.symm) h
    rcases le.eq_or_lt with e'|e'
    · rw [e',d.right i] at neq; exact lt_irrefl _ neq
    linarith only [(p.good i).mw _ _ e' neq.le,d.right i,neq]
  refine ⟨⟨px,fun h => le_antisymm ?_ px⟩,⟨py,fun h => le_antisymm ?_ py⟩⟩
  · by_contra! ht
    have hu : x z i - c.V z i (A z i) < x z i := by linarith
    exact h.ne ((clamp_up (hu.trans_eq ex.symm)).symm.trans ex)
  · by_contra! ht
    have hu : y z i < y z i + c.W z i (B z i) := by linarith
    exact h.ne (ey.symm.trans (clamp_down (d.order i).2.2.le (ey.trans_lt hu)))

end System
end MarkovEquilibrium.Revision.Central.Box
