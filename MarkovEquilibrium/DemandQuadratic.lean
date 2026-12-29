import MarkovEquilibrium.FinitePrimitives

/-!
# Existence of individual multipliers by a finite quadratic minimization

The natural variable is the increment of the power weight r = ζ^(-1/γ).
A nonnegative increment at v raises this variable by the same amount on
every descendant. The corresponding directional derivative of the quadratic
below is twice subtree wealth. This proves existence without positing a KKT
multiplier theorem or imposing a strict inequality on the floor income.
-/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace MarkovEquilibrium.FinitePrimitives
open Model Compatibility
variable {N : Type*} [Fintype N]

/-- A nonnegative quadratic increment for all small positive changes forces
the first-order term to be nonnegative. -/
private theorem one_sided_quadratic {A B ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε)
    (h : ∀ t, 0 < t → t ≤ ε → 0 ≤ 2 * t * B + t^2 * A) :
    0 ≤ B := by
  by_contra! hneg
  let t := min ε (-B / (A + 1))
  have ha : 0 < A + 1 := by linarith
  have ht : 0 < t := lt_min hε (div_pos (neg_pos.mpr hneg) ha)
  have hb : t * (A + 1) ≤ -B := (le_div_iff₀ ha).mp (min_le_right _ _)
  have hs : 2 * B + t * A < 0 := by linarith
  have hn := mul_neg_of_pos_of_neg ht hs
  linarith [h t ht (min_le_left _ _)]

private def weightAt (T : RootedTree N) (r : ℝ) (y : N → ℝ) (n : N) : ℝ :=
  r + ancestorSum T y n

private theorem weightAt_add (T : RootedTree N) (r : ℝ) (y : N → ℝ) (v n : N)
    (t : ℝ) :
    weightAt T r (fun i => y i + if i = v then t else 0) n =
      weightAt T r y n + if T.Ancestor v n then t else 0 := by
  have hs : ∀ i : N, (if T.Ancestor i n then y i + (if i = v then t else 0) else 0) =
      (if T.Ancestor i n then y i else 0) +
      (if i = v then (if T.Ancestor v n then t else 0) else 0) := by
    intro i
    by_cases hi : i = v
    · subst i
      split_ifs <;> simp_all
    · simp [hi]
  simp only [weightAt, ancestorSum, hs, Finset.sum_add_distrib]
  simp [add_assoc]

private def cost (T : RootedTree N) (r : ℝ) (b d y : N → ℝ) : ℝ :=
  ∑ n, (b n * (weightAt T r y n)^2 - 2 * d n * weightAt T r y n)

private theorem cost_continuous (T : RootedTree N) (r : ℝ) (b d : N → ℝ) :
    Continuous (cost T r b d) := by
  have hw (n : N) : Continuous (fun y => weightAt T r y n) := by
    apply Continuous.add continuous_const
    unfold ancestorSum
    apply continuous_finset_sum
    intro i _
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  exact continuous_finset_sum _ fun n _ =>
    (continuous_const.mul ((hw n).pow 2)).sub (continuous_const.mul (hw n))

private theorem cost_add (T : RootedTree N) (r : ℝ) (b d y : N → ℝ)
    (v : N) (t : ℝ) :
    cost T r b d (fun i => y i + if i = v then t else 0) - cost T r b d y =
      2 * t * (∑ n, if T.Ancestor v n then b n * weightAt T r y n - d n else 0) +
        t^2 * (∑ n, if T.Ancestor v n then b n else 0) := by
  simp only [cost, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [weightAt_add]
  split_ifs <;> ring

/-- Existence of powers of the effective weights. Coefficients b and d will
be p(a/p)^(1/γ) and p e, respectively. -/
theorem power_weight_solution (T : RootedTree N) (r : ℝ) (b d : N → ℝ)
    (hr : 0 < r) (hb : ∀ n, 0 < b n) :
    ∃ y : N → ℝ, (∀ v, 0 ≤ y v) ∧
      ∀ v, (0 ≤ ∑ n, if T.Ancestor v n then b n * (r + ancestorSum T y n) - d n else 0) ∧
      (y v = 0 ∨ (∑ n, if T.Ancestor v n then b n * (r + ancestorSum T y n) - d n else 0) = 0) := by
  obtain ⟨U, hU⟩ := (Set.finite_range (fun n => d n / b n)).bddAbove
  let R := max U 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcap (n : N) : d n ≤ b n * R := by
    have hle : d n / b n ≤ U := hU ⟨n, rfl⟩
    rw [mul_comm]
    exact (div_le_iff₀ (hb n)).mp (hle.trans (le_max_left _ _))
  let K := Set.Icc (0 : N → ℝ) (fun _ => R)
  have hne : K.Nonempty := ⟨0, le_rfl, fun _ => hR.le⟩
  have hcompact : IsCompact K := isCompact_Icc
  obtain ⟨y, hy, hmin⟩ := hcompact.exists_isMinOn hne (cost_continuous T r b d).continuousOn
  have hy0 (i : N) : 0 ≤ y i := hy.1 i
  have hyR (i : N) : y i ≤ R := hy.2 i
  refine ⟨y, hy0, ?_⟩
  intro v
  let A := ∑ n, if T.Ancestor v n then b n else 0
  let B := ∑ n, if T.Ancestor v n then b n * weightAt T r y n - d n else 0
  have hA : 0 ≤ A := by
    apply Finset.sum_nonneg
    intro n _
    split_ifs
    · exact (hb n).le
    · exact le_rfl
  have hvar (t : ℝ) (hlo : 0 ≤ y v + t) (hhi : y v + t ≤ R) :
      0 ≤ 2 * t * B + t^2 * A := by
    have hmem : (fun i => y i + if i = v then t else 0) ∈ K := by
      constructor
      · intro i
        by_cases hi : i = v
        · simpa [hi] using hlo
        · simpa [hi] using hy0 i
      · intro i
        by_cases hi : i = v
        · simpa [hi] using hhi
        · simpa [hi] using hyR i
    have h : 0 ≤ cost T r b d (fun i => y i + if i = v then t else 0) - cost T r b d y := sub_nonneg.mpr (hmin hmem)
    rw [cost_add] at h
    exact h
  have hB : 0 ≤ B := by
    rcases (hyR v).lt_or_eq with hlt | heq
    · refine one_sided_quadratic hA (sub_pos.mpr hlt) ?_
      intro t ht hts
      exact hvar t (add_nonneg (hy0 v) ht.le) (by linarith)
    · apply Finset.sum_nonneg
      intro n _
      split_ifs with hv
      · have hval : y v ≤ ancestorSum T y n := by
          unfold ancestorSum
          have hs : ∀ i ∈ Finset.univ, 0 ≤ (if T.Ancestor i n then y i else (0 : ℝ)) := by
            intro i _
            split_ifs
            · exact hy0 i
            · exact le_rfl
          simpa only [if_pos hv] using Finset.single_le_sum hs (Finset.mem_univ v)
        have hle : R ≤ weightAt T r y n := by unfold weightAt; linarith
        exact sub_nonneg.mpr ((hcap n).trans (mul_le_mul_of_nonneg_left hle (hb n).le))
      · exact le_rfl
  refine ⟨hB, ?_⟩
  rcases (hy0 v).eq_or_lt with heq | hpos
  · exact Or.inl heq.symm
  right
  have hneg : 0 ≤ -B := by
    refine one_sided_quadratic hA hpos ?_
    intro t ht hts
    have ht' := hvar (-t) (by linarith) (by linarith [hyR v])
    linarith
  exact le_antisymm (neg_nonneg.mp hneg) hB

end MarkovEquilibrium.FinitePrimitives
