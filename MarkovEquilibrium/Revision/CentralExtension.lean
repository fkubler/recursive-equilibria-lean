import MarkovEquilibrium.Revision.CentralComparison
/-! Lemma 13, Steps 1 and 4. Reduction and gluing. -/
noncomputable section
open scoped Topology
open Set Real Classical
namespace MarkovEquilibrium.Revision.Central
open Sweep TwoAcyclic
universe u
variable {S : Type u} [Fintype S]

def restrict (q : Kernel S) (T : S → Prop) : Kernel {s // T s} where
  β := q.β
  P := fun i j => q.P i.val j.val
  pos := q.pos
  lt := q.lt
  nn := fun i j => q.nn _ _
  row := by
    intro i
    have h := Fintype.sum_subtype_add_sum_subtype T (q.P i.val)
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
      q.nn i.val (j : {j // ¬T j}).val)).trans (h.trans_le (q.row i.val))

def offset (q : Kernel S) (T : S → Prop) (y : S → ℝ) (i : {s // T s}) :=
  q.β * ∑ j : {s // ¬T s}, q.P i.val j.val * y j.val

lemma split_Q (q : Kernel S) (T : S → Prop) (y : S → ℝ) (i : {s // T s}) :
    q.Q i.val y = (restrict q T).Q i (fun j => y j.val) + offset q T y i := by
  unfold Kernel.Q offset
  rw [← Fintype.sum_subtype_add_sum_subtype T (fun j => q.P i.val j * y j),mul_add]
  rfl

lemma offset_zero (q : Kernel S) (T : S → Prop) (y : S → ℝ)
    (hy : ∀ i, ¬ T i → y i = 0) (i : {s // T s}) : offset q T y i = 0 := by
  unfold offset
  simp only [fun j : {s // ¬T s} => hy j.val j.property,mul_zero,Finset.sum_const_zero]

def paste (l : ℝ) (T : S → Prop) (f : S → ℝ → ℝ) (g : {s // T s} → ℝ → ℝ)
    (i : S) (k : ℝ) := if k < l then if h : T i then g ⟨i,h⟩ k else f i l else f i k

omit [Fintype S] in
theorem paste_upper {l k : ℝ} (T : S → Prop) (f : S → ℝ → ℝ) (g : {s // T s} → ℝ → ℝ)
    (i : S) (hk : l ≤ k) : paste l T f g i k = f i k := if_neg (not_lt.mpr hk)

omit [Fintype S] in
theorem paste_in {l k : ℝ} (T : S → Prop) (f : S → ℝ → ℝ) (g : {s // T s} → ℝ → ℝ)
    (i : S) (hk : k < l) (hi : T i) : paste l T f g i k = g ⟨i,hi⟩ k := by
  rw [paste,if_pos hk,dif_pos hi]

omit [Fintype S] in
theorem paste_out {l k : ℝ} (T : S → Prop) (f : S → ℝ → ℝ) (g : {s // T s} → ℝ → ℝ)
    (i : S) (hk : k < l) (hi : ¬T i) : paste l T f g i k = f i l := by
  rw [paste,if_pos hk,dif_neg hi]

theorem paste_Q (q : Kernel S) {l k : ℝ} (T : S → Prop) (f : S → ℝ → ℝ)
    (g : {s // T s} → ℝ → ℝ) (i : {s // T s}) (hk : k < l) :
    q.Q i.val (fun j => paste l T f g j k) =
      (restrict q T).Q i (fun j => g j k) + offset q T (fun j => f j l) i := by
  rw [split_Q q T _ i]
  unfold offset
  simp only [fun j : {s // T s} => paste_in T f g j.val hk j.property,
    fun j : {s // ¬T s} => paste_out T f g j.val hk j.property]

def glue (l : ℝ) (T : S → Prop) (r : Rule S) (d : Rule {s // T s}) : Rule S where
  L := paste l T r.L d.L
  X := paste l T r.X d.X
  Y := paste l T r.Y d.Y

variable {p : Problem S} {l a : ℝ} {r : Rule S}

theorem nonentry (m : Middle p l a r) (i : S) (hi : 0 < r.X i l) :
    r.L i l = l :=
  le_antisymm (le_of_not_gt (fun hh => hi.ne' (m.valid.rise i l ⟨le_rfl,m.le⟩ hh)))
    (m.valid.maps i (show l ∈ Icc l a from ⟨le_rfl,m.le⟩)).1

structure Lower (p : Problem S) (l : ℝ) (r : Rule S) (T : S → Prop)
    (d : Rule {s // T s}) : Prop where
  set : ∀ i, T i ↔ 0 < r.X i l
  below : ∀ i k, k < l → d.L i k < l
  mono : ∀ i, Monotone (d.L i)
  reach : ∃ F : Finset ℝ, ∀ i k, d.L i k = k ∨ d.L i k ∈ F
  idem : ∀ i k, d.L i (d.L i k) = d.L i k
  x : ∀ i k, 0 ≤ d.X i k
  y : ∀ i k, 0 ≤ d.Y i k
  rise : ∀ i k, k < d.L i k → d.X i k = 0
  fall : ∀ i k, d.L i k < k → d.Y i k = 0
  recX : ∀ i k, k < l → d.X i k = p.v i.val (d.L i k) +
    (restrict p.q T).Q i (fun j => d.X j (d.L i k))
  recY : ∀ i k, k < l → d.Y i k = p.w i.val (d.L i k) + offset p.q T (fun j => r.Y j l) i +
    (restrict p.q T).Q i (fun j => d.Y j (d.L i k))

def Smaller (S : Type u) [Fintype S] : Prop :=
  ∀ (R : Type u) [Fintype R], Fintype.card R < Fintype.card S →
    ∀ p : Problem R, ∃ r, Valid p univ r

theorem lower_preserving (m : Middle p l a r)
    (C : ∀ R : Type u, Rule R → Prop)
    (ih : ∀ (R : Type u) [Fintype R], Fintype.card R < Fintype.card S →
      ∀ p : Problem R, ∃ d, Valid p univ d ∧ C R d) :
    ∃ d, C _ d ∧ Lower p l r (fun i => 0 < r.X i l) d := by
  let T := fun i => 0 < r.X i l
  have hl : l ∈ Icc l a := ⟨le_rfl,m.le⟩
  have ht : Fintype.card {s // T s} < Fintype.card S := by
    obtain ⟨i,hi⟩ := m.left
    exact Fintype.card_subtype_lt (x := i) (show ¬T i from not_lt.mpr hi.le)
  let x := fun i => r.X i l
  let y := fun i => r.Y i l
  let b := offset p.q T y
  have hb (i : {s // T s}) : 0 ≤ b i :=
    mul_nonneg p.q.pos.le (Finset.sum_nonneg (fun j _ =>
      mul_nonneg (p.q.nn _ _) (m.valid.y _ _ hl)))
  choose v w hg he hv using fun i : {s // T s} =>
    modify (add_constant (p.good i.val) (hb i)) l
  let P : Problem {s // T s} := ⟨restrict p.q T,v,w,hg⟩
  obtain ⟨d,hd,cd⟩ := ih _ ht P
  have hX (i : {s // T s}) : x i.val = P.v i l + P.q.Q i (fun j => x j.val) := by
    have heq := m.valid.recX i.val l hl
    rw [nonentry m _ i.property,split_Q p.q T _ i,
      offset_zero p.q T _ (fun j hj => le_antisymm (not_lt.mp hj) (m.valid.x j _ hl)),
      add_zero] at heq
    exact heq.trans (congrArg (· + P.q.Q i (fun j => x j.val)) (he i l le_rfl).1.symm)
  have hY (i : {s // T s}) : y i.val = P.w i l + P.q.Q i (fun j => y j.val) := by
    have heq := m.valid.recY i.val l hl
    rw [nonentry m _ i.property,split_Q p.q T _ i] at heq
    change r.Y i.val l = w i l + (restrict p.q T).Q i (fun j => r.Y j.val l)
    rw [(he i l le_rfl).2,heq]
    unfold b y
    ring
  have hbound := eq108 hd hX hY (fun i => m.valid.y i.val l hl)
    (fun i k hk => (he i l le_rfl).1.trans_le (hv i k hk))
  have hstay (i : {s // T s}) (k : ℝ) (hk : k < l) : d.L i k < l := by
    by_contra! hn
    have hh := hbound i _ hn
    have hh' : d.X i (d.L i k) = d.X i k := by
      rw [hd.recX i (d.L i k) (mem_univ _),hd.idem _ _ (mem_univ _)]
      exact (hd.recX i k (mem_univ _)).symm
    rw [hh',hd.rise i k (mem_univ _) (hk.trans_le hn)] at hh
    exact not_lt.mpr hh i.property
  obtain ⟨F,hF⟩ := hd.reach
  refine ⟨d,cd,fun _ => Iff.rfl,hstay,fun i => monotoneOn_univ.mp (hd.mono i),
    ⟨F,fun i k => hF i k (mem_univ _)⟩,fun i k => hd.idem i k (mem_univ _),
    fun i k => hd.x i k (mem_univ _),fun i k => hd.y i k (mem_univ _),
    fun i k => hd.rise i k (mem_univ _),fun i k => hd.fall i k (mem_univ _),?_,?_⟩
  · intro i k hk
    exact (hd.recX i k (mem_univ _)).trans
      (congrArg (· + P.q.Q i (fun j => d.X j (d.L i k))) (he i _ (hstay i k hk).le).1)
  · intro i k hk
    exact (hd.recY i k (mem_univ _)).trans
      (congrArg (· + P.q.Q i (fun j => d.Y j (d.L i k))) (he i _ (hstay i k hk).le).2)

theorem lower (m : Middle p l a r) (ih : Smaller S) :
    ∃ d, Lower p l r (fun i => 0 < r.X i l) d := by
  obtain ⟨d,_,hd⟩ := lower_preserving m (fun _ _ => True) (fun R _ h p =>
    let ⟨d,hd⟩ := ih R h p
    ⟨d,hd,trivial⟩)
  exact ⟨d,hd⟩

variable {T : S → Prop} {d : Rule {s // T s}}

theorem glued (m : Middle p l a r) (hd : Lower p l r T d) :
    Valid p (Iic a) (glue l T r d) := by
  have hl : l ∈ Icc l a := ⟨le_rfl,m.le⟩
  have pr (i : S) (hi : ¬T i) : r.X i l = 0 :=
    le_antisymm (not_lt.mp (fun h => hi ((hd.set i).mpr h))) (m.valid.x _ _ hl)
  have here (i : S) (k : ℝ) (hk : k ∈ Iic a) :
      let R := glue l T r d
      R.L i k ≤ a ∧ 0 ≤ R.X i k ∧ 0 ≤ R.Y i k ∧
      (k < R.L i k → R.X i k = 0) ∧ (R.L i k < k → R.Y i k = 0) ∧
      R.X i k = p.v i (R.L i k) + p.q.Q i (fun j => R.X j (R.L i k)) ∧
      R.Y i k = p.w i (R.L i k) + p.q.Q i (fun j => R.Y j (R.L i k)) ∧
      R.L i (R.L i k) = R.L i k := by
    dsimp only [glue]
    rcases lt_or_ge k l with h|h
    · by_cases hi : T i
      · let s : {s // T s} := ⟨i,hi⟩
        have hs := hd.below s k h
        simp only [paste_in T _ _ i h hi]
        refine ⟨hs.le.trans m.le,hd.x _ _,hd.y _ _,hd.rise _ _,hd.fall _ _,?_,?_,?_⟩
        · rw [paste_Q p.q T _ _ s hs,offset_zero p.q T _ pr,add_zero]
          exact hd.recX _ _ h
        · rw [paste_Q p.q T _ _ s hs]
          have hh := hd.recY s k h
          rw [add_assoc,add_comm (offset _ _ _ _)] at hh
          exact hh
        · rw [paste_in T _ _ i hs hi]
          exact hd.idem _ _
      · have hu := m.valid.maps i hl
        simp only [paste_out T _ _ i h hi,paste_upper T _ _ _ hu.1]
        exact ⟨hu.2,m.valid.x _ _ hl,m.valid.y _ _ hl,fun _ => pr _ hi,
          fun hh => (not_lt.mpr (h.le.trans hu.1) hh).elim,
          m.valid.recX _ _ hl,m.valid.recY _ _ hl,m.valid.idem _ _ hl⟩
    · have ht : k ∈ Icc l a := ⟨h,hk⟩
      have hu := m.valid.maps i ht
      simp only [paste_upper T _ _ _ h,paste_upper T _ _ _ hu.1]
      exact ⟨hu.2,m.valid.x _ _ ht,m.valid.y _ _ ht,m.valid.rise _ _ ht,m.valid.fall _ _ ht,
        m.valid.recX _ _ ht,m.valid.recY _ _ ht,m.valid.idem _ _ ht⟩
  refine ⟨fun i k hk => (here i k hk).1,?_,?_,fun i k hk => (here i k hk).2.1,
    fun i k hk => (here i k hk).2.2.1, fun i k hk => (here i k hk).2.2.2.1,
    fun i k hk => (here i k hk).2.2.2.2.1, fun i k hk => (here i k hk).2.2.2.2.2.1,
    fun i k hk => (here i k hk).2.2.2.2.2.2.1,fun i k hk => (here i k hk).2.2.2.2.2.2.2⟩
  · intro i x hx y hy hxy
    dsimp only [glue]
    rcases lt_or_ge y l with h|h
    · by_cases hi : T i
      · rw [paste_in T _ _ i h hi,paste_in T _ _ i (hxy.trans_lt h) hi]
        exact hd.mono _ hxy
      · rw [paste_out T _ _ i h hi,paste_out T _ _ i (hxy.trans_lt h) hi]
    · rw [paste_upper T _ _ _ h]
      have ym : y ∈ Icc l a := ⟨h,hy⟩
      rcases lt_or_ge x l with h'|h'
      · by_cases hi : T i
        · rw [paste_in T _ _ i h' hi]
          exact (hd.below _ _ h').le.trans (m.valid.maps i ym).1
        · rw [paste_out T _ _ i h' hi]
          exact m.valid.mono i hl ym h
      · rw [paste_upper T _ _ _ h']
        exact m.valid.mono i ⟨h',hx⟩ ym hxy
  · obtain ⟨F,hF⟩ := m.valid.reach
    obtain ⟨G,hG⟩ := hd.reach
    refine ⟨insert l (F ∪ G),fun i k hk => ?_⟩
    dsimp only [glue]
    rcases lt_or_ge k l with h|h
    · by_cases hi : T i
      · rw [paste_in T _ _ i h hi]
        exact (hG _ _).imp_right (fun e => Finset.mem_insert_of_mem
          (Finset.mem_union.mpr (.inr e)))
      · rw [paste_out T _ _ i h hi]
        right
        rcases hF i l hl with e|e
        · rw [e]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inl e))
    · rw [paste_upper T _ _ _ h]
      exact (hF _ _ ⟨h,hk⟩).imp_right (fun e => Finset.mem_insert_of_mem
        (Finset.mem_union.mpr (.inl e)))

/-- The full lower-side extension result, with the smaller-problem
induction hypothesis from Lemma 13. -/
theorem lemma13 (m : Middle p l a r) (ih : Smaller S) :
    ∃ R : Rule S, Valid p (Iic a) R ∧ ∀ i k, l ≤ k →
      R.L i k = r.L i k ∧ R.X i k = r.X i k ∧ R.Y i k = r.Y i k := by
  obtain ⟨D,hD⟩ := lower m ih
  refine ⟨_,glued m hD,fun i k hk => ?_⟩
  simp only [glue,paste_upper _ _ _ _ hk,and_self]

end MarkovEquilibrium.Revision.Central
