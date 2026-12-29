import MarkovEquilibrium.Model

/-! Section 7, Definition 3. An event tree contains exactly the histories with
positive probability. A bound is recorded by a covering finset, so that a
cardinality bound of zero never holds by default for an infinite support. -/
noncomputable section
namespace MarkovEquilibrium.Revision
open Model

variable {H S J : Type*} [Fintype H] [Fintype S]
variable (M : Economy H S) (T : EventTree M J) (z : AllocationPrices H J)

def Support : Set (H → ℝ) := Set.range (nodeWeights M T z)

def SupportBound (n : ℕ) : Prop :=
  ∃ F : Finset (H → ℝ), F.card ≤ n ∧ ∀ j, nodeWeights M T z j ∈ F

theorem bound_iff (n : ℕ) :
    SupportBound M T z n ↔ (Support M T z).Finite ∧ (Support M T z).ncard ≤ n := by
  classical
  constructor
  · rintro ⟨F, hc, hf⟩
    have h : Support M T z ⊆ (F : Set (H → ℝ)) := by
      rintro _ ⟨j,rfl⟩
      exact hf j
    exact ⟨F.finite_toSet.subset h, (Set.ncard_le_ncard h F.finite_toSet).trans
      (by simpa using hc)⟩
  · rintro ⟨hf,hc⟩
    exact ⟨hf.toFinset, by rwa [← Set.ncard_eq_toFinset_card _ hf], fun j => hf.mem_toFinset.mpr ⟨j,rfl⟩⟩

theorem bound_of_scalar {α : Type*} (x : J → α) (f : α → H → ℝ)
    (hf : ∀ j, nodeWeights M T z j = f (x j))
    {n : ℕ} (cover : ∃ F : Finset α, F.card ≤ n ∧ ∀ j, x j ∈ F) :
    SupportBound M T z n := by
  classical
  obtain ⟨F, hF, h⟩ := cover
  exact ⟨F.image f, Finset.card_image_le.trans hF,
    fun j => Finset.mem_image.mpr ⟨x j, h j, (hf j).symm⟩⟩

end MarkovEquilibrium.Revision
