import MarkovEquilibrium.Revision.JumpGeometry
import MarkovEquilibrium.Revision.CentralSwap

/-! Proposition 3 reduced to Lemma 12, with additional invariants
for the budget and support arguments in Theorem 5(a). -/
noncomputable section
namespace MarkovEquilibrium.Revision.Jump
open Classical Set TwoAcyclic Central Filter
open scoped Topology
universe u
variable {S : Type u} [Fintype S]
variable {p : Problem S} {r : Rule S} {l v : ℝ} {T U : S → Prop}
    {d : Rule {s // T s}} {e : Rule {s // U s}}

theorem paste_ready (m : Middle p l v r)
    (low : Lower p l r T d) (high : Lower p.swap (-v) r.swap U e)
    (hd : Ready d.L) (he : Ready e.L) (small : Fintype.card S ≤ 3) :
    Ready (both l v T U r d e).L := by
  let L := (both l v T U r d e).L
  have lo (i : S) (k : ℝ) (hk : k ≤ v) : L i k = (glue l T r d).L i k := by
    simp only [L,both,Rule.swap,glue,paste_upper _ _ _ _ (neg_le_neg hk),neg_neg]
  have hi (i : S) (k : ℝ) (hk : k ≤ -l) :
      reflect L i k = (glue (-v) U r.swap e).L i k := by
    have hl : l ≤ -k := by linarith
    simp only [reflect,L,both,Rule.swap,glue,neg_neg,paste,if_neg (not_lt.mpr hl),
      if_neg (not_lt.mpr m.le)]
  constructor
  · intro z
    rcases lt_or_ge z l with h|h
    · exact below_geo m low hd lo z h
    rcases le_or_gt z v with f|f
    · exact combine_geo (middle_left m low lo z ⟨h,f⟩)
        (middle_left m.swap high hi (-z) ⟨neg_le_neg f,neg_le_neg h⟩)
    · exact flip_geo (below_geo m.swap high he hi (-z) (neg_lt_neg f))
  · intro s x hx
    change L s x = x at hx
    rcases le_total x v with h|h
    · exact count_lower m low hd small lo s x h hx
    · exact reflect_covered (count_lower m.swap high he small hi s (-x)
        (neg_le_neg (m.le.trans h)) (by simp [reflect,hx]))

/-- The remaining central-interval statement of Appendix C.2. -/
def CentralExistence (n : ℕ) : Prop :=
  ∀ (R : Type u) [Fintype R] [Nonempty R], Fintype.card R ≤ n →
    ∀ P : Problem R, ∃ l v r, Middle P l v r

theorem proposition3_of_central {n : ℕ} (small : n ≤ 3) (central : CentralExistence.{u} n)
    {S : Type u} [Fintype S] (hcard : Fintype.card S ≤ n) (P : Problem S) :
    ∃ r, Valid P univ r ∧ Ready r.L := by
  by_cases h : Nonempty S
  · letI : Nonempty S := h
    obtain ⟨a,b,R,m⟩ := central S hcard P
    let C := fun (A : Type u) (y : Rule A) => ∀ [Fintype A], Ready y.L
    have ih (A : Type u) [instA : Fintype A] (hl : Fintype.card A < Fintype.card S) (q : Problem A) :
        ∃ d, Valid q univ d ∧ C A d := by
      obtain ⟨D,vd,rd⟩ := proposition3_of_central small central (hl.le.trans hcard) q
      refine ⟨D,vd,?_⟩
      intro inst
      exact (show (∀ f : Fintype A, @Ready A f D.L) from fun f =>
        (congrArg (fun i => @Ready A i D.L) (Subsingleton.elim instA f)).mp rd) inst
    obtain ⟨d,rd,hd⟩ := lower_preserving m C ih
    obtain ⟨e,re,he⟩ := lower_preserving m.swap C ih
    exact ⟨_,sides m hd he,paste_ready m hd he rd re (hcard.trans small)⟩
  · letI : IsEmpty S := not_nonempty_iff.mp h
    let r : Rule S := ⟨fun _ x => x,fun _ _ => 0,fun _ _ => 0⟩
    refine ⟨r,⟨?_,?_,⟨∅,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
    all_goals first | exact isEmptyElim | exact fun _ => Eventually.of_forall (fun _ => isEmptyElim)
termination_by Fintype.card S
decreasing_by exact hl

end MarkovEquilibrium.Revision.Jump
