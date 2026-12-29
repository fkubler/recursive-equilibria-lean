import MarkovEquilibrium.Revision.PairResponse
import MarkovEquilibrium.Revision.ThreeSupport

/-! Two states. The second scalar crossing either produces two distinct
endpoints or a stationary interval. No degree hypothesis is needed. -/
noncomputable section
namespace MarkovEquilibrium.Revision
open Classical Set Central Sweep
open scoped Topology
universe u
variable {S : Type u} [Fintype S]
namespace Pair
open Values TwoAcyclic
variable {p : Problem S} {b : Box p} {i j : S}

lemma Split.jump (h : Split b i j) {l u : ℝ} (lu : l ≤ u)
    (hl : b.b j ≤ l) (hu : u ≤ b.a i)
    (hx : valAt p.q p.v i u l i = 0) (hy : valAt p.q p.w i u l j = 0) :
    ExistsMiddle p := by
  let L := mix i u l
  let X := valAt p.q p.v i u l
  let Y := valAt p.q p.w i u l
  have xx : ∀ s, 0 ≤ X s := by
    refine beyond p.q ?_ hx.ge
    intro s hs
    rw [mix_other hs]; exact h.rise hl s hs
  have yy : ∀ s, 0 ≤ Y s := by
    refine beyond p.q ?_ hy.ge
    intro s hs
    have e := (h.cover s).resolve_right hs
    subst s
    rw [mix_self]; exact w_sign b i (hu.trans (b.order i).2.1.le)
  have maps : ∀ s, L s ∈ Icc l u := by
    intro s
    by_cases e : s = i
    · subst s; simpa [L] using (show u ∈ Icc l u from ⟨lu,le_rfl⟩)
    · rw [show L s = l from mix_other e _ _]; exact ⟨le_rfl,lu⟩
  refine ⟨l,u,⟨fun s _ => L s,fun s _ => X s,fun s _ => Y s⟩,lu,
    ⟨fun s _ _ => maps s,fun _ _ _ _ _ _ => le_rfl,⟨Finset.univ.image L,
      fun s _ _ => Or.inr (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩)⟩,
      fun s _ _ => xx s,fun s _ _ => yy s,?_,?_,fun s _ _ => recV p.q _ s,
      fun s _ _ => recV p.q _ s,fun _ _ _ => rfl⟩,⟨i,hx⟩,⟨j,hy⟩,?_⟩
  · intro s k hk lt
    by_cases e : s = i
    · subst s; exact hx
    exact (not_lt.mpr ((mix_other e u l).trans_le hk.1) lt).elim
  · intro s k hk lt
    rcases h.cover s with e|e
    · subst s; exact (not_lt.mpr (hk.2.trans_eq (mix_self i u l).symm) lt).elim
    · subst s; exact hy
  · intro s
    exact ⟨L s,L s,(maps s).1,le_rfl,(maps s).2,
      fun k _ => (max_eq_left (min_le_left (L s) k)).symm⟩

lemma first_zero {l u : ℝ} (lu : l ≤ u) {G : ℝ → ℝ} (cg : Continuous G)
    (gl : 0 ≤ G l) (gu : G u < 0) :
    ∃ t ∈ Icc l u, G t = 0 ∧ ∀ z, z ∈ Icc l t → 0 ≤ G z := by
  obtain ⟨t,ht,⟨_,_,eq⟩,pos⟩ :=
    Kernel.hit (fun (_ : Unit) k => G (-k)) (fun _ => cg.comp continuous_id.neg)
      (neg_le_neg lu) ⟨(),Finset.mem_univ _,by simpa only [neg_neg] using gu⟩
      (fun s => by simpa only [neg_neg] using gl)
  refine ⟨-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,eq,?_⟩
  intro z hz
  simpa only [neg_neg] using pos () (Finset.mem_univ _) (-z) ⟨by linarith [hz.2],neg_le_neg hz.1⟩

theorem Split.middle (h : Split b i j) : ExistsMiddle p := by
  letI : Nonempty S := ⟨i⟩
  obtain ⟨x,cx,hx⟩ := h.response
  let G := fun t => valAt p.q p.w i (max (x t) t) t j
  have cg : Continuous G :=
    joint p.q (fun s => (p.good s).cw) i j (cx.max continuous_id) continuous_id
  have gl : 0 ≤ G (b.b j) := by
    apply positive
    intro s
    by_cases e : s = i
    · subst s
      rw [mix_self]
      exact w_sign b i ((max_le (hx _ le_rfl).1 h.gap.le).trans (b.order i).2.1.le)
    · rw [mix_other e,(h.cover s).resolve_left e,b.right]
  have eq (t : ℝ) (xt : x t ≤ t) : G t = Y p j t := by
    simp only [G,Y,valAt,max_eq_right xt,mix_eq]
  have gu : G b.hi < 0 := by
    rw [eq _ ((hx _ (b.order j).2.2.le).1.trans
      ((b.order i).2.1.le.trans (b.order i).2.2.le))]
    exact negative p.q (w_short b) j
  obtain ⟨t,ht,zero,pos⟩ := first_zero (b.order j).2.2.le cg gl gu
  rcases le_total t (x t) with le|le
  · unfold G at zero
    rw [max_eq_left le] at zero
    exact h.jump le ht.1 (hx _ ht.1).1 (hx _ ht.1).2.1 zero
  have yt := (eq t le).symm.trans zero
  have ti : t ≤ b.b i := by
    by_contra! neg
    have n (s : S) : p.w s t < 0 := by
      have st : b.b s < t := by
        rcases h.cover s with e|e
        · subst s; exact neg
        · subst s; exact h.gap.trans ((b.order i).2.1.trans neg)
      exact ((p.good s).mw _ _ st (b.right s).le).trans_eq (b.right s)
    exact (negative p.q n j).ne yt
  have lo := (b.order j).1.le.trans ((b.order j).2.1.le.trans ht.1)
  have xt : ∀ s, 0 ≤ X p s t := beyond p.q (h.rise ht.1) ((hx t ht.1).2.2.mpr le)
  obtain ⟨a,ha,lx,xx⟩ := entry b lo xt
  refine stationary ha.2 xx ?_ lx ⟨j,yt⟩
  intro s z hz
  apply beyond p.q (h.fall (hz.2.trans ti)) _ s
  rcases le_total z (b.b j) with zj|zj
  · apply positive
    intro r
    by_cases e : r = j
    · subst r; exact w_sign b j zj
    · exact h.fall (hz.2.trans ti) _ e
  · exact (pos _ ⟨zj,hz.2⟩).trans_eq (eq _ ((hx z zj).2.2.mp (xx i z hz)))

end Pair

theorem lemma12_two [Nonempty S] (size : Fintype.card S ≤ 2) (p : Problem S) :
    ExistsMiddle p := by
  obtain ⟨b⟩ := box p
  by_cases h : ∀ i j, b.a i ≤ b.b j
  · exact Pair.overlap b h
  push_neg at h
  obtain ⟨i,j,lt⟩ := h
  have ne : i ≠ j := by rintro rfl; exact (b.order i).2.1.asymm lt
  apply Pair.Split.middle (b := b) (i := i) (j := j)
  refine ⟨ne,?_,lt⟩
  intro s
  by_contra! n
  have c : ({s,i,j} : Finset S).card = 3 := by simp [n.1,n.2,ne]
  have hm := Finset.card_le_univ ({s,i,j} : Finset S)
  omega

theorem central_two : Jump.CentralExistence.{u} 2 :=
  fun _ _ _ size p => lemma12_two size p

theorem theorem5a_two {J : Type*} [Countable J] (M : Model.Economy Bool S)
    (T : Model.EventTree M J) (size : Fintype.card S ≤ 2) : TriangularMarkov M T :=
  theorem5a_of_central M T (size.trans (by decide)) (fun R _ _ hr p =>
    lemma12_two (hr.trans size) p)

end MarkovEquilibrium.Revision
