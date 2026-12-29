import MarkovEquilibrium.DegreeGluing
import MarkovEquilibrium.DegreeRepresentative

/-!
# Brouwer degree at zero

A continuous map on a finite-dimensional real coordinate space whose zeros
form a compact set has a regular representative. The signed count of that
representative is independent of every choice by `index_invariant`.
The proofs here import no economic primitives.
-/

noncomputable section
namespace MarkovEquilibrium.Degree
open FinitePrimitives
open scoped Classical
variable {N : Type*} [Fintype N] {F G : (N → ℝ) → (N → ℝ)}

theorem simple_of_regular (hr : RegularZeros F) : SimpleZeros F :=
  fun z hz => ⟨(hr z hz).1.hasFDerivAt.differentiableAt, (hr z hz).2⟩

/-- A witness consists of a map in the given homotopy class and a finite
enumeration of all its simple zeros. -/
def SignedCount (F : (N → ℝ) → (N → ℝ)) (d : ℤ) : Prop :=
  ∃ (G : (N → ℝ) → (N → ℝ)) (s : Finset (N → ℝ)),
    CompactZeroHomotopy F G ∧ SimpleZeros G ∧ (∀ z, z ∈ s ↔ G z = 0) ∧
    (∑ z ∈ s, if 0 < jacDet G z then (1 : ℤ) else -1) = d

theorem signedCount_unique {a b : ℤ} (ha : SignedCount F a) (hb : SignedCount F b) :
    a = b := by
  obtain ⟨A, s, hf, hA, hs, rfl⟩ := ha
  obtain ⟨B, t, hg, hB, ht, rfl⟩ := hb
  exact index_invariant (hom_trans (hom_symm hf) hg) hA hB s t hs ht

theorem signedCount_exists (h : Good F) : ∃ d, SignedCount F d := by
  obtain ⟨A, hA, ha⟩ := regular_representative F h.1 h.2
  have hr := simple_of_regular ha
  have hfin := simple_zeros_finite (hom_good hA).2.2 hr
  exact ⟨_, A, hfin.toFinset, hA, hr, fun z => hfin.mem_toFinset, rfl⟩

/-- Integer Brouwer degree at zero. For maps outside the domain of the
theorem the total Lean function is extended by zero. -/
def degree (F : (N → ℝ) → (N → ℝ)) : ℤ :=
  if h : Good F then (signedCount_exists h).choose else 0

theorem degree_spec (h : Good F) : SignedCount F (degree F) := by
  rw [degree, dif_pos h]
  exact (signedCount_exists h).choose_spec

/-- Homotopies must keep all zeros in one common compact set. -/
theorem invariance (h : CompactZeroHomotopy F G) : degree F = degree G := by
  obtain ⟨hf, hg⟩ := hom_good h
  obtain ⟨B, s, hb, hs⟩ := degree_spec hg
  exact signedCount_unique (degree_spec hf) ⟨B, s, hom_trans h hb, hs⟩

/-- Compute degree from any enumeration of the simple zeros. -/
theorem index_formula (hc : Continuous F) (hk : IsCompact {x | F x = 0})
    (hr : SimpleZeros F) (s : Finset (N → ℝ)) (hs : ∀ z, z ∈ s ↔ F z = 0) :
    (∑ z ∈ s, if 0 < jacDet F z then (1 : ℤ) else -1) = degree F :=
  signedCount_unique ⟨F, s, hom_refl ⟨hc, hk⟩, hr, hs, rfl⟩ (degree_spec ⟨hc, hk⟩)

/-- Existence of the enumeration is also a conclusion. -/
theorem signed_index_sum (hc : Continuous F) (hk : IsCompact {x | F x = 0})
    (hr : SimpleZeros F) :
    ∃ s : Finset (N → ℝ), (∀ z, z ∈ s ↔ F z = 0) ∧
      (∑ z ∈ s, if 0 < jacDet F z then (1 : ℤ) else -1) = degree F := by
  have hf := simple_zeros_finite hk hr
  have hs (z) : z ∈ hf.toFinset ↔ F z = 0 := hf.mem_toFinset
  exact ⟨_, hs, index_formula hc hk hr _ hs⟩

theorem normalization (N : Type*) [Fintype N] : degree (id : (N → ℝ) → (N → ℝ)) = 1 := by
  have hk : IsCompact {x : N → ℝ | id x = 0} := by
    simp
  have hd (x : N → ℝ) : jacDet id x = 1 := by simp [jacDet]
  have hr : SimpleZeros (id : (N → ℝ) → (N → ℝ)) :=
    fun x _ => ⟨differentiableAt_id, by rw [hd]; exact one_ne_zero⟩
  rw [← index_formula continuous_id hk hr {0} (by simp)]
  simp [hd]

/-- In particular, nonzero degree certifies existence, even if some zeros
are singular or the map fails to be differentiable at its zeros. -/
theorem exists_zero (hc : Continuous F) (hk : IsCompact {x | F x = 0})
    (hd : degree F ≠ 0) : ∃ x, F x = 0 := by
  by_contra! hn
  have hr : SimpleZeros F := fun x hx => (hn x hx).elim
  apply hd
  rw [← index_formula hc hk hr ∅ (by simp [hn])]
  exact Finset.sum_empty

/-- The earlier three-field interface is now an output of the construction. -/
def rules (N : Type*) [Fintype N] : DegreeRules N where
  degree := degree
  normalization := normalization N
  invariance := fun _ _ h => invariance h
  regular_value := fun _ hc hk hr => signed_index_sum hc hk (simple_of_regular hr)

end MarkovEquilibrium.Degree
