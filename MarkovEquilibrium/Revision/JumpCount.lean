import MarkovEquilibrium.Revision.JumpPath
import MarkovEquilibrium.Revision.CentralExtension

/-! Appendix C.2, Step 4. An invariant set for each initial ratio gives
the triangular bound on the entire tree, including all possible branches. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Jump
open Classical Set TwoAcyclic Central
variable {S : Type*} [Fintype S]

def triangle (S : Type*) [Fintype S] := Fintype.card S * (Fintype.card S + 1) / 2

def Covered (L : S → ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ F : Finset ℝ, F.card ≤ triangle S ∧ x ∈ F ∧ ∀ s y, y ∈ F → L s y ∈ F

structure Ready (L : S → ℝ → ℝ) : Prop where
  geo : Geometry L
  count : ∀ s x, L s x = x → Covered L x

def reflect (L : S → ℝ → ℝ) := fun (i : S) (x : ℝ) => -L i (-x)

theorem reflect_covered {L : S → ℝ → ℝ} {x : ℝ} (h : Covered (reflect L) (-x)) :
    Covered L x := by
  obtain ⟨F,hF,hx,hold⟩ := h
  refine ⟨F.image Neg.neg, Finset.card_image_le.trans hF,
    Finset.mem_image.mpr ⟨-x,hx,neg_neg _⟩,?_⟩
  intro s y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨_,hold s z hz,neg_neg _⟩

variable {p : Problem S} {r : Rule S} {l u : ℝ} {T : S → Prop}
  {d : Rule {s // T s}}

lemma arithmetic {n t : ℕ} (h : n ≤ 3) (ht : t < n) :
    t * (t+1)/2 + ((n-t) + (n-1)) ≤ n*(n+1)/2 := by
  interval_cases n <;> interval_cases t <;> decide

lemma arithmetic_center {n : ℕ} (h : n ≤ 3) (hn : 0 < n) :
    2*(n-1)+1 ≤ n*(n+1)/2 := by
  interval_cases n <;> decide

theorem count_lower (m : Middle p l u r) (low : Lower p l r T d) (hd : Ready d.L)
    (small : Fintype.card S ≤ 3)
    {L : S → ℝ → ℝ} (he : ∀ s k, k ≤ u → L s k = (glue l T r d).L s k)
    (s : S) (x : ℝ) (hx : x ≤ u) (hs : L s x = x) : Covered L x := by
  letI : Nonempty S := ⟨s⟩
  choose a b hl ha hb h using m.intervals
  have cen (i : S) (k : ℝ) (hk : k ∈ Icc l u) : L i k = clamp (a i) (b i) k :=
    (he i k hk.2).trans ((paste_upper _ _ _ i hk.1).trans (h i k hk))
  have ain (i : S) : a i ∈ Icc l u := ⟨hl i,(ha i).trans (hb i)⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  let B := (Finset.univ.erase j).image b
  have cb : B.card ≤ Fintype.card S - 1 :=
    Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem hj,Finset.card_univ])
  have down (i : S) (y : ℝ) (hy : y ∈ Icc l u) (hyj : y ≤ b j) (lt : L i y < y) :
      L i y ∈ B := by
    have e := cen i y hy
    have f : L i y = b i := e.trans (clamp_down (ha i) (e.symm.trans_lt lt))
    have ne : i ≠ j := by rintro rfl; exact (not_lt.mpr hyj) (f.symm.trans_lt lt)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,f.symm⟩
  have up (i : S) (y : ℝ) (hy : y ∈ Icc l u) (lt : y < L i y) : L i y = a i :=
    (cen i y hy).trans (clamp_up (lt.trans_eq (cen i y hy)))
  have bx (t : S) : b t ≤ b j := hmax t (Finset.mem_univ _)
  rcases le_or_gt l x with hx'|hx'
  · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
    let A := (Finset.univ.erase i).image a
    have ca : A.card ≤ Fintype.card S - 1 :=
      Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem hi,Finset.card_univ])
    let G := insert x (A ∪ B)
    have cg : G.card ≤ triangle S := by
      have hG : G.card ≤ (A ∪ B).card + 1 := Finset.card_insert_le _ _
      have := Finset.card_union_le A B
      unfold triangle
      exact le_trans (by omega : G.card ≤ 2*(Fintype.card S - 1)+1)
        (arithmetic_center small Fintype.card_pos)
    have xmem : x ∈ Icc (a s) (b s) := by
      have e := (cen s x ⟨hx',hx⟩).symm.trans hs
      exact e ▸ clamp_mem (ha s) x
    have ax (t : S) : a i ≤ a t := hmin t (Finset.mem_univ _)
    have mem (y : ℝ) (hy : y ∈ G) : y ∈ Icc (a i) (b j) := by
      rcases Finset.mem_insert.mp hy with rfl|h
      · exact ⟨(ax s).trans xmem.1,xmem.2.trans (bx s)⟩
      rcases Finset.mem_union.mp h with h|h
      · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
        exact ⟨ax t,(ha t).trans (bx t)⟩
      · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
        exact ⟨(ax t).trans (ha t),bx t⟩
    refine ⟨G,cg,Finset.mem_insert_self _ _,?_⟩
    intro t y hy
    have yy := mem y hy
    have yc : y ∈ Icc l u := ⟨(hl i).trans yy.1,yy.2.trans (hb j)⟩
    rcases lt_trichotomy (L t y) y with e|e|e
    · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inr (down t y yc yy.2 e)))
    · rwa [e]
    · have eq := up t y yc e
      have ne : t ≠ i := by rintro rfl; exact (not_lt.mpr yy.1) (e.trans_eq eq)
      exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inl
        (Finset.mem_image.mpr ⟨t,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,eq.symm⟩)))
  · have inc (i : S) (hi : T i) (k : ℝ) (hk : k < l) : L i k = d.L ⟨i,hi⟩ k :=
      (he i k (hk.le.trans m.le)).trans (paste_in _ _ _ _ hk hi)
    have first (i : S) : r.L i l = a i := by
      rw [h i l ⟨le_rfl,m.le⟩,clamp,min_eq_right ((hl i).trans (ha i)),max_eq_left (hl i)]
    have out (i : S) (hi : ¬T i) (k : ℝ) (hk : k < l) : L i k = a i :=
      (he i k (hk.le.trans m.le)).trans ((paste_out _ _ _ _ hk hi).trans (first _))
    have ts : T s := by
      by_contra no
      exact (not_le.mpr hx') ((hl s).trans_eq ((out s no x hx').symm.trans hs))
    have ht : Fintype.card {s // T s} < Fintype.card S := by
      obtain ⟨i,hi⟩ := m.left
      exact Fintype.card_subtype_lt (x := i) (show ¬T i from
        fun h => (not_lt.mpr hi.le) ((low.set i).mp h))
    obtain ⟨F,cf,xf,hold⟩ := hd.count ⟨s,ts⟩ x ((inc s ts x hx').symm.trans hs)
    let P := F.filter (fun k => k < l)
    let A := Finset.univ.image (fun i : {s // ¬T s} => a i.val)
    have card : Fintype.card {s // ¬T s} = Fintype.card S - Fintype.card {s // T s} :=
      Fintype.card_subtype_compl T
    have ca : A.card ≤ Fintype.card S - Fintype.card {s // T s} :=
      Finset.card_image_le.trans (by rw [Finset.card_univ,card])
    have cp : P.card ≤ triangle {s // T s} := (Finset.card_filter_le _ _).trans cf
    refine ⟨P ∪ (A ∪ B), ?_, Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨xf,hx'⟩)),?_⟩
    · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add cp
        ((Finset.card_union_le _ _).trans (Nat.add_le_add ca cb))).trans (arithmetic small ht))
    intro t y hy
    rw [Finset.mem_union] at hy ⊢
    rcases hy with hp|hc
    · obtain ⟨hf,lt⟩ := Finset.mem_filter.mp hp
      by_cases hT : T t
      · rw [inc t hT y lt]
        exact Or.inl (Finset.mem_filter.mpr ⟨hold _ y hf,low.below _ _ lt⟩)
      · rw [out t hT y lt]
        exact Or.inr (Finset.mem_union.mpr (.inl
          (Finset.mem_image.mpr ⟨⟨t,hT⟩,Finset.mem_univ _,rfl⟩)))
    right
    have yy : y ∈ Icc l (b j) := by
      rcases Finset.mem_union.mp hc with e|e
      · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp e
        exact ⟨hl _,(ha _).trans (bx _)⟩
      · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp e
        exact ⟨(hl _).trans (ha _),bx _⟩
    have yc : y ∈ Icc l u := ⟨yy.1,yy.2.trans (hb j)⟩
    rcases lt_trichotomy (L t y) y with e|e|e
    · exact Finset.mem_union.mpr (.inr (down _ _ yc yy.2 e))
    · rwa [e]
    · have eq := up _ _ yc e
      have nt : ¬T t := by
        intro hT
        have et := (first t).symm.trans (nonentry m t ((low.set t).mp hT))
        exact (not_lt.mpr yy.1) (e.trans_eq (eq.trans et))
      exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
        ⟨⟨t,nt⟩,Finset.mem_univ _,eq.symm⟩))

end MarkovEquilibrium.Revision.Jump
