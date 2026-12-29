import MarkovEquilibrium.Revision.CentralBounds
noncomputable section
open Set Classical
namespace MarkovEquilibrium.Revision.Central.Box
open TwoAcyclic
variable {S : Type*} [Fintype S] {p : Problem S} (d : Box p)

def lower : S × Bool → ℝ := fun i => if i.2 then d.b i.1 else d.lo
def upper : S × Bool → ℝ := fun i => if i.2 then d.hi else d.a i.1
def space := Icc d.lower d.upper
abbrev Guess := ↥d.space

instance compact : CompactSpace d.Guess := isCompact_iff_compactSpace.mp isCompact_Icc
theorem ordered : d.lower ≤ d.upper := by
  rintro ⟨i,b⟩
  cases b
  · exact (d.order i).1.le
  · exact (d.order i).2.2.le

variable {d}
def x (z : d.Guess) (i : S) := z.val (i,false)
def y (z : d.Guess) (i : S) := z.val (i,true)

theorem xmem (z : d.Guess) (i : S) : x z i ∈ Icc d.lo (d.a i) :=
  ⟨z.property.1 (i,false),z.property.2 (i,false)⟩
theorem ymem (z : d.Guess) (i : S) : y z i ∈ Icc (d.b i) d.hi :=
  ⟨z.property.1 (i,true),z.property.2 (i,true)⟩

variable [Nonempty S]
def α (z : d.Guess) := Finset.univ.sup' Finset.univ_nonempty (x z)
def δ (z : d.Guess) := Finset.univ.inf' Finset.univ_nonempty (y z)
def A (z : d.Guess) (i : S) := max (min (α z) (δ z)) (x z i)
def B (z : d.Guess) (i : S) := min (α z) (y z i)

lemma xle (z : d.Guess) (i : S) : x z i ≤ α z :=
  Finset.le_sup' (x z) (Finset.mem_univ i)
lemma yle (z : d.Guess) (i : S) : δ z ≤ y z i :=
  Finset.inf'_le (y z) (Finset.mem_univ i)
lemma top (z : d.Guess) : ∃ i, x z i = α z := by
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (x z)
  exact ⟨i,he.symm⟩
lemma bottom (z : d.Guess) : ∃ i, y z i = δ z := by
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (y z)
  exact ⟨i,he.symm⟩
lemma ab (z : d.Guess) (i : S) :
    d.lo ≤ A z i ∧ A z i ≤ B z i ∧ B z i ≤ d.hi := by
  have xy := (xmem z i).2.trans ((d.order i).2.1.le.trans (ymem z i).1)
  exact ⟨(xmem z i).1.trans (le_max_right _ _),
    max_le (min_le_min le_rfl (yle z i)) (le_min (xle z i) xy),
    (min_le_right _ _).trans (ymem z i).2⟩

omit [Nonempty S] in
lemma cx (i : S) : Continuous (fun z : d.Guess => x z i) :=
  (continuous_apply _).comp continuous_subtype_val
omit [Nonempty S] in
lemma cy (i : S) : Continuous (fun z : d.Guess => y z i) :=
  (continuous_apply _).comp continuous_subtype_val
lemma ca : Continuous (fun z : d.Guess => α z) :=
  Continuous.finset_sup'_apply _ (fun i _ => cx i)
lemma cb : Continuous (fun z : d.Guess => δ z) :=
  Continuous.finset_inf'_apply _ (fun i _ => cy i)
lemma cA (i : S) : Continuous (fun z : d.Guess => A z i) := (ca.min cb).max (cx i)
lemma cB (i : S) : Continuous (fun z : d.Guess => B z i) := ca.min (cy i)

end MarkovEquilibrium.Revision.Central.Box
