import MarkovEquilibrium.Revision.JumpCount

/-! The local alternatives needed for the budget argument are preserved
when extending both ends of a central interval. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Jump
open Classical Set TwoAcyclic Central Filter
open scoped Topology
variable {S : Type*} [Fintype S]

def Left (L : S → ℝ → ℝ) (z x : ℝ) (s : S) : Prop :=
  L s x = L s z ∨ (L s z = z ∧ (L s x = x ∨ (L s x < x ∧ Linked L z (L s x))))

variable {p : Problem S} {r : Rule S} {l u : ℝ} {T : S → Prop}
  {d : Rule {s // T s}} {L : S → ℝ → ℝ}

def LocalGeo (L : S → ℝ → ℝ) (z : ℝ) : Prop :=
  ∀ᶠ x in 𝓝 z, ∀ s, L s x = L s z ∨ (L s z = z ∧ (L s x = x ∨
    (((x < z ∧ L s x < x) ∨ (z < x ∧ x < L s x)) ∧ Linked L z (L s x))))

lemma below_geo (m : Middle p l u r) (low : Lower p l r T d) (hd : Ready d.L)
    (he : ∀ s k, k ≤ u → L s k = (glue l T r d).L s k)
    (z : ℝ) (hz : z < l) :
    LocalGeo L z := by
  have inc (i : S) (hi : T i) (k : ℝ) (hk : k < l) : L i k = d.L ⟨i,hi⟩ k :=
    (he i k (hk.le.trans m.le)).trans (paste_in _ _ _ _ hk hi)
  have out (i : S) (hi : ¬T i) (k : ℝ) (hk : k < l) : L i k = r.L i l :=
    (he i k (hk.le.trans m.le)).trans (paste_out _ _ _ _ hk hi)
  filter_upwards [hd.geo z,eventually_lt_nhds hz] with x h hl i
  by_cases hi : T i
  · let s : {i // T i} := ⟨i,hi⟩
    rw [inc i hi x hl,inc i hi z hz]
    rcases h s with e | ⟨e,w | ⟨j,C,hc,c⟩⟩
    · exact Or.inl e
    · exact Or.inr ⟨e,.inl w⟩
    · refine Or.inr ⟨e,.inr ⟨j,C ∩ Iio l,⟨hc,low.below _ _ hl⟩,?_⟩⟩
      rintro y ⟨hy,hy'⟩ t
      by_cases ht : T t
      · rw [inc t ht _ hy',inc t ht _ hz]
        rcases c y hy ⟨t,ht⟩ with f|⟨f,hf⟩
        · exact Or.inl f
        · exact Or.inr ⟨f,hf,low.below _ _ hy'⟩
      · exact Or.inl ((out t ht _ hy').trans (out t ht _ hz).symm)
  · exact Or.inl ((out i hi _ hl).trans (out i hi _ hz).symm)

lemma at_left (m : Middle p l u r) (low : Lower p l r T d)
    (he : ∀ s k, k ≤ u → L s k = (glue l T r d).L s k) :
    ∀ᶠ x in 𝓝 l, x < l → ∀ i, Left L l x i := by
  have inc (i : S) (hi : T i) (k : ℝ) (hk : k < l) : L i k = d.L ⟨i,hi⟩ k :=
    (he i k (hk.le.trans m.le)).trans (paste_in _ _ _ _ hk hi)
  have out (i : S) (hi : ¬T i) (k : ℝ) (hk : k < l) : L i k = r.L i l :=
    (he i k (hk.le.trans m.le)).trans (paste_out _ _ _ _ hk hi)
  have eq (i : S) : L i l = r.L i l :=
    (he i l m.le).trans (paste_upper _ _ _ _ le_rfl)
  have stays (i : S) (hi : T i) : L i l = l :=
    (eq i).trans (nonentry m i ((low.set i).mp hi))
  have link (y : ℝ) (hy : y < l) : Linked L l y := by
    refine ⟨Iio l,hy,?_⟩
    intro k hk i
    by_cases hi : T i
    · refine Or.inr ⟨stays i hi,?_⟩
      rw [inc i hi k hk]
      exact low.below _ _ hk
    · exact Or.inl ((out i hi k hk).trans (eq i).symm)
  obtain ⟨F,hF⟩ := low.reach
  have close : ∀ᶠ x in 𝓝 l, ∀ y ∈ F, y < l → y < x := by
    apply (eventually_all_finset F).mpr
    intro y _
    by_cases h : y < l
    · exact (eventually_gt_nhds h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ he => (h he).elim
  filter_upwards [close] with x hc hx i
  by_cases hi : T i
  · refine Or.inr ⟨stays i hi,?_⟩
    rw [inc i hi x hx]
    rcases hF ⟨i,hi⟩ x with e|e
    · exact Or.inl e
    · have lt := low.below ⟨i,hi⟩ x hx
      exact Or.inr ⟨hc _ e lt,link _ lt⟩
  · exact Or.inl ((out i hi _ hx).trans (eq i).symm)

lemma middle_left (m : Middle p l u r) (low : Lower p l r T d)
    (he : ∀ s k, k ≤ u → L s k = (glue l T r d).L s k)
    (z : ℝ) (hz : z ∈ Icc l u) :
    ∀ᶠ x in 𝓝 z, x < z → ∀ i, Left L z x i := by
  rcases hz.1.eq_or_lt with h|h
  · subst z; exact at_left m low he
  have hs : ∀ᶠ x in 𝓝 z, ∀ i, x < z → Left L z x i := by
    apply eventually_all.mpr
    intro i
    obtain ⟨a,b,ha,ab,hb,hc⟩ := m.intervals i
    have cent (x : ℝ) (hx : x ∈ Icc l u) : L i x = clamp a b x :=
      (he i x hx.2).trans ((paste_upper _ _ _ _ hx.1).trans (hc x hx))
    rcases le_or_gt z a with e|e
    · filter_upwards [eventually_gt_nhds h] with x hl hx
      left
      rw [cent x ⟨hl.le,hx.le.trans hz.2⟩,cent z hz,clamp,
        max_eq_left ((min_le_right _ _).trans (hx.le.trans e)),clamp,
        max_eq_left ((min_le_right _ _).trans e)]
    rcases le_or_gt z b with f|f
    · filter_upwards [eventually_gt_nhds e] with x h' hx
      right
      rw [cent z hz,cent x ⟨ha.trans h'.le,hx.le.trans hz.2⟩,clamp_fixed ⟨e.le,f⟩,
        clamp_fixed ⟨h'.le,hx.le.trans f⟩]
      exact ⟨rfl,.inl rfl⟩
    · filter_upwards [eventually_gt_nhds f] with x h' hx
      left
      rw [cent z hz,cent x ⟨ha.trans (ab.trans h'.le),hx.le.trans hz.2⟩,clamp,
        min_eq_left h'.le,clamp,min_eq_left f.le]
  exact hs.mono fun _ h hx i => h i hx

omit [Fintype S] in
lemma flip_link {x z : ℝ} (h : Linked (reflect L) (-z) (-x)) : Linked L z x := by
  obtain ⟨C,hx,h⟩ := h
  refine ⟨{k | -k ∈ C},hx,?_⟩
  intro y hy t
  simpa [reflect] using h (-y) hy t

omit [Fintype S] in
lemma flip_geo {z : ℝ} (h : LocalGeo (reflect L) (-z)) : LocalGeo L z := by
  have hn : Tendsto (fun x : ℝ => -x) (𝓝 z) (𝓝 (-z)) := continuous_neg.continuousAt
  unfold LocalGeo at h
  filter_upwards [hn.eventually h] with x hx i
  have hh := hx i
  simp only [reflect,neg_neg,neg_inj,neg_lt_neg_iff] at hh
  rcases hh with e | ⟨e,f|⟨j,link⟩⟩
  · exact Or.inl e
  · exact Or.inr ⟨e,.inl f⟩
  · exact Or.inr ⟨e,.inr ⟨j.symm,flip_link link⟩⟩

omit [Fintype S] in
lemma combine_geo {z : ℝ} (lo : ∀ᶠ x in 𝓝 z, x < z → ∀ i, Left L z x i)
    (hi : ∀ᶠ x in 𝓝 (-z), x < -z → ∀ i, Left (reflect L) (-z) x i) :
    LocalGeo L z := by
  have hn : Tendsto (fun x : ℝ => -x) (𝓝 z) (𝓝 (-z)) := continuous_neg.continuousAt
  filter_upwards [lo,hn.eventually hi] with x l h i
  rcases lt_trichotomy x z with e|e|e
  · rcases l e i with f|⟨f,g|⟨j,link⟩⟩
    · exact Or.inl f
    · exact Or.inr ⟨f,.inl g⟩
    · exact Or.inr ⟨f,.inr ⟨.inl ⟨e,j⟩,link⟩⟩
  · exact Or.inl (congrArg _ e)
  · have hh := h (neg_lt_neg e) i
    simp only [Left,reflect,neg_neg,neg_inj,neg_lt_neg_iff] at hh
    rcases hh with f|⟨f,g|⟨j,link⟩⟩
    · exact Or.inl f
    · exact Or.inr ⟨f,.inl g⟩
    · exact Or.inr ⟨f,.inr ⟨.inr ⟨e,j⟩,flip_link link⟩⟩

end MarkovEquilibrium.Revision.Jump
