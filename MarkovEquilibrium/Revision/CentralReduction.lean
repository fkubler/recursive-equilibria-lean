import MarkovEquilibrium.Revision.CentralFixed
/-! Appendix C.2, Lemma 12, Steps 2 and 3. Only the selection
of a separated fixed point in Step 4 is required below. -/
noncomputable section
open Set Classical
namespace MarkovEquilibrium.Revision.Central
open Sweep TwoAcyclic
variable {S : Type*} [Fintype S] [Nonempty S] {p : Problem S}

def Stationary (p : Problem S) (t : ℝ) (V W : S → ℝ) : Prop :=
  (∀ i, V i = p.v i t + p.q.Q i V) ∧ (∀ i, W i = p.w i t + p.q.Q i W) ∧
    (∀ i, 0 ≤ V i) ∧ (∀ i, 0 ≤ W i)

omit [Nonempty S] in
theorem Stationary.interval {V W : S → ℝ} {t : ℝ} (h : Stationary p t V W)
    (hv : ∃ i, V i = 0) (hw : ∃ i, W i = 0) : ConstantInterval p := by
  refine ⟨t,t,fun i _ => V i,fun i _ => W i,le_rfl,?_,?_,fun i _ _ => h.2.2.1 i,
    fun i _ _ => h.2.2.2 i,hv,hw⟩
  · intro i k hk
    rw [le_antisymm hk.2 hk.1]
    exact h.1 i
  · intro i k hk
    rw [le_antisymm hk.2 hk.1]
    exact h.2.1 i

namespace Box.System
variable {d : Box p} {c : d.System} {z : d.Guess}

theorem separated (fix : c.next z = z.val) (sep : δ z < α z) :
    Separate p (δ z) (α z) (A z) (B z) (c.V z) (c.W z) := by
  obtain ⟨i,hi⟩ := top z
  obtain ⟨j,hj⟩ := bottom z
  have he s : A z s = max (δ z) (x z s) := by rw [A,min_eq_right sep.le]
  have hl := (d.order j).1.trans ((d.order j).2.1.trans_le ((ymem z j).1.trans_eq hj))
  have hu := (hi.symm.trans_le (xmem z i).2).trans_lt
    ((d.order i).2.1.trans (d.order i).2.2)
  refine ⟨sep,fun s => ⟨by rw [he]; exact le_max_left _ _,(ab z s).2.1,min_le_left _ _⟩,
    ⟨i,by rw [he,hi,max_eq_right sep.le]⟩,
    ⟨j,by rw [B,hj,min_eq_right sep.le]⟩,fun s k _ => c.rv z s k,
    fun s k _ => c.rw z s k,fun s => (signs fix s).1.1,fun s => (signs fix s).2.1,?_,?_⟩
  · intro s h
    rw [he] at h
    exact (signs fix s).1.2 (hl.trans ((lt_max_iff.mp h).resolve_left (lt_irrefl _)))
  · intro s h
    exact (signs fix s).2.2 (((min_lt_iff.mp h).resolve_left (lt_irrefl _)).trans hu)

theorem overlap (fix : c.next z = z.val) (e : α z ≤ δ z) :
    Stationary p (α z) (fun i => c.V z i (α z)) (fun i => c.W z i (α z)) := by
  have ea i : A z i = α z := by rw [A,min_eq_left e,max_eq_left (xle z i)]
  have eb i : B z i = α z := min_eq_left (e.trans (yle z i))
  have hc (i : S) : clamp (A z i) (B z i) (α z) = α z := clamp_fixed ⟨(ea i).le,(eb i).ge⟩
  have hx i : 0 ≤ c.V z i (α z) := by rw [← ea i]; exact (signs fix i).1.1
  have hy i : 0 ≤ c.W z i (α z) := by rw [← eb i]; exact (signs fix i).2.1
  refine ⟨?_,?_,hx,hy⟩
  · intro i
    simpa only [hc,fun j => max_eq_right (hx j)] using c.rv z i (α z)
  · intro i
    simpa only [hc,fun j => max_eq_right (hy j)] using c.rw z i (α z)

theorem step3 (fix : c.next z = z.val) (e : α z ≤ δ z) (hn : ¬ConstantInterval p) :
    α z < δ z ∧ (∃ i, c.V z i (α z) = 0) ∧ (∀ i, 0 < c.W z i (α z)) := by
  obtain ⟨i,hi⟩ := top z
  obtain ⟨j,hj⟩ := bottom z
  have h := overlap fix e
  let V := fun i => c.V z i (α z)
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ V Finset.univ_nonempty
  have hmax : V k ≤ d.M := by
    have he : V k = p.v k (α z) + p.q.Q k V := h.1 k
    have hq := p.q.upper k (v := V) (h.2.2.1 k) (fun t => hk t (Finset.mem_univ _))
    by_contra! hlt
    linarith only [mul_pos (sub_pos.mpr p.q.lt) (sub_pos.mpr hlt),he,hq,d.vx k (α z)]
  have lo : d.lo < x z i := by
    rcases (xmem z i).1.eq_or_lt with e'|e'
    · have he := h.1 i
      have hq := p.q.upper i (v := V) d.pos.le (fun t => (hk t (Finset.mem_univ _)).trans hmax)
      have hv := d.shortX i
      rw [e',hi] at hv
      change V i = p.v i (α z) + p.q.Q i V at he
      linarith only [he,hq,hv,show 0 ≤ V i from h.2.2.1 i]
    · exact e'
  have ex : ∃ i, c.V z i (α z) = 0 := by
    have eq := (signs fix i).1.2 lo
    rw [A,min_eq_left e,max_eq_left (xle z i)] at eq
    exact ⟨i,eq⟩
  have py (t : S) : 0 < c.W z t (α z) :=
    (h.2.2.2 t).lt_of_ne (fun h0 => hn (h.interval ex ⟨t,h0.symm⟩))
  refine ⟨e.lt_of_ne ?_,ex,py⟩
  intro eq
  have hu := (hi.symm.trans_le (xmem z i).2).trans_lt
    ((d.order i).2.1.trans (d.order i).2.2)
  have ey := (signs fix j).2.2 ((hj.trans eq.symm).trans_lt hu)
  rw [B,min_eq_left (e.trans (yle z j))] at ey
  exact (py j).ne' ey

end Box.System
end MarkovEquilibrium.Revision.Central
