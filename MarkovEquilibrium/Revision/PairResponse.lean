import MarkovEquilibrium.Revision.PairValues

/-! The first household's response to a proposed lower endpoint.
The equation is scalar even with self transitions and zero transition
probabilities, since all future values are included in the resolvent. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Pair
open Classical Set Central Sweep Values
open scoped Topology
variable {S : Type*} [Fintype S] {p : Problem S} (b : Box p) {i j : S}

/-- A continuous, uniquely determined response with a compact range. -/
lemma root {a z : ℝ} (az : a ≤ z) (f : ℝ → ℝ → ℝ)
    (hc : Continuous (fun t : ℝ × ℝ => f t.1 t.2))
    (lt : ∀ t, f t a ≤ 0) (gt : ∀ t, 0 ≤ f t z)
    (mono : ∀ t, StrictMonoOn (f t) (Icc a z)) :
    ∃ x : ℝ → ℝ, Continuous x ∧ ∀ t, x t ∈ Icc a z ∧ f t (x t) = 0 := by
  have ex (t : ℝ) : ∃! x : Icc a z, f t x = 0 := by
    have c : Continuous (f t) := hc.comp (continuous_const.prodMk continuous_id)
    obtain ⟨u,hu,eq⟩ := intermediate_value_Icc az c.continuousOn
      (show (0 : ℝ) ∈ Icc (f t a) (f t z) from ⟨lt t,gt t⟩)
    exact ⟨⟨u,hu⟩,eq,fun y hy => Subtype.ext ((mono t).injOn y.property hu (hy.trans eq.symm))⟩
  choose x hx using fun t => (ex t).exists
  refine ⟨fun t => x t,continuous_subtype_val.comp ?_,fun t => ⟨(x t).property,hx t⟩⟩
  rw [continuous_iff_isClosed]
  intro A hA
  let R : Set (ℝ × Icc a z) := {t | f t.1 t.2 = 0}
  have hr : IsClosed R := isClosed_eq
    (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) continuous_const
  have eq : x ⁻¹' A = Prod.fst '' (R ∩ Prod.snd ⁻¹' A) := by
    ext t
    constructor
    · intro h
      exact ⟨(t,x t),⟨hx t,h⟩,rfl⟩
    · rintro ⟨⟨k,y⟩,⟨hy,hm⟩,rfl⟩
      change x k ∈ A
      rw [(ex k).unique (hx k) hy]
      exact hm
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (hr.inter (hA.preimage continuous_snd))

structure Split (i j : S) : Prop where
  ne : i ≠ j
  cover : ∀ s, s = i ∨ s = j
  gap : b.b j < b.a i

variable {b}
lemma Split.rise (h : Split b i j) {t : ℝ} (ht : b.b j ≤ t) (s : S) (hs : s ≠ i) :
    0 ≤ p.v s t := by
  rw [(h.cover s).resolve_left hs]
  exact v_sign b j ((b.order j).2.1.le.trans ht)

lemma Split.fall (h : Split b i j) {t : ℝ} (ht : t ≤ b.b i) (s : S) (hs : s ≠ j) :
    0 ≤ p.w s t := by
  rw [(h.cover s).resolve_right hs]
  exact w_sign b i ht

lemma Split.response (h : Split b i j) :
    ∃ x : ℝ → ℝ, Continuous x ∧ ∀ t, b.b j ≤ t →
      x t ≤ b.a i ∧ valAt p.q p.v i (x t) t i = 0 ∧ (0 ≤ X p i t ↔ x t ≤ t) := by
  let f := fun t u => valAt p.q p.v i u (max (b.b j) t) i
  have c : Continuous (fun t : ℝ × ℝ => f t.1 t.2) :=
    joint p.q (fun s => (p.good s).cv) i i continuous_snd (continuous_const.max continuous_fst)
  have lt (t : ℝ) : f t b.lo ≤ 0 := by
    let y := fun s => p.v s (mix i b.lo (max (b.b j) t) s)
    have bd := cap p.q (x := y) b.pos.le (fun s => b.vx s _)
    change V p.q y i ≤ 0
    rw [recV]
    have e : y i = p.v i b.lo := by simp [y]
    linarith only [e,b.shortX i,p.q.upper i b.pos.le bd]
  have gt (t : ℝ) : 0 ≤ f t (b.a i) := by
    apply positive
    intro s
    by_cases e : s = i
    · subst s; rw [mix_self,b.left]
    · rw [mix_other e]
      exact h.rise (le_max_left _ _) s e
  obtain ⟨x,cx,hx⟩ := root (b.order i).1.le f c lt gt
    (fun _ _ _ _ hu lt => strict_i b i lt hu.2 _)
  refine ⟨x,cx,?_⟩
  intro t ht
  have hx₁ := (hx t).1.2
  have hx₂ : valAt p.q p.v i (x t) t i = 0 := by simpa only [f,max_eq_right ht] using (hx t).2
  have e : X p i t = valAt p.q p.v i t t i := by simp [X,valAt]
  refine ⟨hx₁,hx₂,?_⟩
  constructor
  · intro pos
    by_contra! neg
    rw [e] at pos
    exact not_le.mpr (strict_i b i neg hx₁ t) (hx₂.trans_le pos)
  · intro xt
    rcases le_total (b.a i) t with ha|ha
    · apply positive
      intro s
      by_cases es : s = i
      · subst s; exact v_sign b i ha
      exact h.rise ht s es
    rw [e,← hx₂]
    rcases xt.eq_or_lt with he|hl
    · rw [he]
    exact (strict_i b i hl ha _).le

end MarkovEquilibrium.Revision.Pair
