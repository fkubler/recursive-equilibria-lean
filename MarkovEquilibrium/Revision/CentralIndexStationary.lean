import MarkovEquilibrium.Revision.CentralIndexCorrection
/-! On the overlapping region the augmented correction coincides with
its restriction to a one dimensional slice. -/
noncomputable section
open Set Classical
namespace MarkovEquilibrium.Revision.Central.Box
open Sweep TwoAcyclic
variable {S : Type*} [Fintype S] [Nonempty S] {p : Problem S} (d : Box p)

def slice (t : ℝ) : d.Aug :=
  (⟨d.upper,d.ordered,le_rfl⟩,⟨clamp d.lo d.hi t,clamp_mem (by
    obtain ⟨i⟩ := ‹Nonempty S›
    exact (d.order i).1.le.trans ((d.order i).2.1.le.trans (d.order i).2.2.le)) _⟩)
lemma slice_cont : Continuous d.slice :=
  continuous_const.prodMk ((clamp_continuous _ _).subtype_mk _)
lemma slice_gap (t : ℝ) : (d.slice t).2.val ≤ δ (d.slice t).1 := by
  obtain ⟨i,hi⟩ := bottom (d.slice t).1
  rw [← hi]
  exact (d.slice t).2.property.2

variable {d}

lemma clip_unique (q : Kernel S) (v V U : S → ℝ)
    (r : ∀ i, V i = v i + q.Q i (fun j => max 0 (V j)))
    (s : ∀ i, U i = v i + q.Q i (fun j => max 0 (U j))) : V = U := by
  have le (X Y : S → ℝ)
      (a : ∀ i, X i = v i + q.Q i (fun j => max 0 (X j)))
      (b : ∀ i, Y i = v i + q.Q i (fun j => max 0 (Y j))) : ∀ i, X i ≤ Y i := by
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
      (fun i => X i - Y i) Finset.univ_nonempty
    intro i
    by_contra! hn
    have hp := (sub_pos.mpr hn).trans_le (hk i (Finset.mem_univ _))
    have hq : q.Q k (fun j => max 0 (X j)) - q.Q k (fun j => max 0 (Y j)) ≤
        q.β * (X k - Y k) := by
      rw [← q.sub]
      apply q.upper _ hp.le
      intro j
      rw [sub_le_iff_le_add]
      exact max_le (add_nonneg hp.le (le_max_left _ _)) (by
        linarith only [hk j (Finset.mem_univ _),le_max_right (0:ℝ) (Y j)])
    linarith only [a k,b k,hq,mul_lt_mul_of_pos_right q.lt hp]
  exact funext fun i => le_antisymm (le V U r s i) (le U V s r i)

namespace AugSys
variable (c : d.AugSys)

def X (t : ℝ) (i : S) := c.V (d.slice t) i t
def Y (t : ℝ) (i : S) := c.W (d.slice t) i t
lemma cx (i : S) : Continuous (fun t => c.X t i) :=
  (c.cv i).comp (d.slice_cont.prodMk continuous_id)
lemma cy (i : S) : Continuous (fun t => c.Y t i) :=
  (c.cw i).comp (d.slice_cont.prodMk continuous_id)

lemma ends (z : d.Aug) (h : z.2.val ≤ δ z.1) (i : S) :
    AA z i = z.2.val ∧ BB z i = z.2.val :=
  ⟨by rw [AA,min_eq_left h,max_eq_left (min_le_left _ _)],min_eq_left (h.trans (yle z.1 i))⟩

lemma stationary (z : d.Aug) (h : z.2.val ≤ δ z.1) {t : ℝ} (et : z.2.val = t) :
    (∀ i, c.V z i t = p.v i t + p.q.Q i (fun j => max 0 (c.V z j t))) ∧
    (∀ i, c.W z i t = p.w i t + p.q.Q i (fun j => max 0 (c.W z j t))) := by
  have he j : clamp (AA z j) (BB z j) t = t :=
    clamp_fixed ⟨((ends z h j).1.trans et).le,((ends z h j).2.trans et).ge⟩
  exact ⟨fun i => by simpa only [he] using c.rv z i t,
    fun i => by simpa only [he] using c.rw z i t⟩

lemma rx (t : ℝ) (ht : t ∈ Icc d.lo d.hi) :
    ∀ i, c.X t i = p.v i t + p.q.Q i (fun j => max 0 (c.X t j)) :=
  (c.stationary (d.slice t) (d.slice_gap t) (clamp_fixed ht)).1
lemma ry (t : ℝ) (ht : t ∈ Icc d.lo d.hi) :
    ∀ i, c.Y t i = p.w i t + p.q.Q i (fun j => max 0 (c.Y t j)) :=
  (c.stationary (d.slice t) (d.slice_gap t) (clamp_fixed ht)).2

lemma corner (z : d.Aug) (h : z.2.val ≤ δ z.1) :
    (∀ i, x (c.next z) i = clamp d.lo (d.a i) (z.2.val - c.X z.2.val i)) ∧
    (∀ i, y (c.next z) i = clamp (d.b i) d.hi (z.2.val + c.Y z.2.val i)) := by
  obtain ⟨r,s⟩ := c.stationary z h rfl
  have ev := clip_unique p.q (fun i => p.v i z.2.val) (fun i => c.V z i z.2.val) (c.X z.2.val)
    r (c.rx _ z.2.property)
  have ew := clip_unique p.q (fun i => p.w i z.2.val) (fun i => c.W z i z.2.val) (c.Y z.2.val)
    s (c.ry _ z.2.property)
  constructor
  · intro i
    change clamp d.lo (d.a i) (AA z i - c.V z i (AA z i)) = _
    rw [(ends z h i).1,show c.V z i z.2.val = c.X z.2.val i from congrFun ev i]
  · intro i
    change clamp (d.b i) d.hi (BB z i + c.W z i (BB z i)) = _
    rw [(ends z h i).2,show c.W z i z.2.val = c.Y z.2.val i from congrFun ew i]

lemma collapse (z : d.Aug) (h : z.2.val ≤ δ z.1) :
    c.next z = c.next (d.slice z.2.val) := by
  obtain ⟨a,b⟩ := c.corner z h
  obtain ⟨a',b'⟩ := c.corner _ (d.slice_gap z.2.val)
  have e : (d.slice z.2.val).2.val = z.2.val := clamp_fixed z.2.property
  rw [e] at a' b'
  apply Subtype.ext
  funext i
  rcases i with ⟨i,b₀⟩
  cases b₀
  · exact (a i).trans (a' i).symm
  · exact (b i).trans (b' i).symm

end AugSys
end MarkovEquilibrium.Revision.Central.Box
