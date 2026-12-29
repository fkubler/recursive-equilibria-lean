import MarkovEquilibrium.DegreeDefinitions

/-! Continuous maps with compact zero sets and homotopies with uniformly
bounded zero sets. Reversing time and concatenating preserve this property. -/

namespace MarkovEquilibrium.Degree
open MarkovEquilibrium.FinitePrimitives
variable {N : Type*}

def Good (F : (N → ℝ) → (N → ℝ)) : Prop := Continuous F ∧ IsCompact {x | F x = 0}

variable {F G H : (N → ℝ) → (N → ℝ)}

theorem hom_good (h : CompactZeroHomotopy F G) : Good F ∧ Good G := by
  obtain ⟨p, hp, h0, h1, K, hK, hz⟩ := h
  have hend (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (A : (N → ℝ) → (N → ℝ))
      (ha : ∀ y, p (t, y) = A y) : Good A := by
    have hc : Continuous A := by
      rw [← funext ha]
      exact hp.comp (continuous_const.prodMk continuous_id)
    exact ⟨hc, hK.of_isClosed_subset (isClosed_eq hc continuous_const)
      (fun x hx => hz t ht x ((ha x).trans hx))⟩
  exact ⟨hend 0 (by simp) F h0, hend 1 (by simp) G h1⟩

theorem hom_refl (h : Good F) : CompactZeroHomotopy F F :=
  ⟨fun p => F p.2, h.1.comp continuous_snd, fun _ => rfl, fun _ => rfl,
    _, h.2, fun _ _ _ hx => hx⟩

theorem hom_symm (h : CompactZeroHomotopy F G) : CompactZeroHomotopy G F := by
  obtain ⟨p, hp, h0, h1, K, hK, hz⟩ := h
  refine ⟨fun z => p (1 - z.1, z.2), by fun_prop, ?_, ?_, K, hK, ?_⟩
  · simpa using h1
  · simpa using h0
  · intro t ht
    exact hz (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩

theorem hom_trans (hf : CompactZeroHomotopy F G) (hg : CompactZeroHomotopy G H) :
    CompactZeroHomotopy F H := by
  have hc := (hom_good hf).2.1
  obtain ⟨p, hp, hp0, hp1, K, hK, hzp⟩ := hf
  obtain ⟨q, hq, hq0, hq1, L, hL, hzq⟩ := hg
  -- Hold one path at the common endpoint while traversing the other.
  let r : ℝ × (N → ℝ) → (N → ℝ) := fun z =>
    p (min (2 * z.1) 1, z.2) + q (max (2 * z.1 - 1) 0, z.2) - G z.2
  refine ⟨r, by unfold r; fun_prop, ?_, ?_, K ∪ L, hK.union hL, ?_⟩
  · intro y
    norm_num [r, hp0, hq0]
  · intro y
    norm_num [r, hp1, hq1]
  · intro t ht y hy
    rcases le_total (2 * t) 1 with h | h
    · left
      apply hzp (2 * t) ⟨mul_nonneg (by norm_num) ht.1, h⟩ y
      simpa only [r, min_eq_left h, max_eq_right (sub_nonpos.mpr h), hq0,
        add_sub_cancel_right] using hy
    · right
      apply hzq (2 * t - 1) ⟨sub_nonneg.mpr h, by linarith [ht.2]⟩ y
      simpa only [r, min_eq_right h, max_eq_left (sub_nonneg.mpr h), hp1,
        add_sub_cancel_left] using hy

end MarkovEquilibrium.Degree
