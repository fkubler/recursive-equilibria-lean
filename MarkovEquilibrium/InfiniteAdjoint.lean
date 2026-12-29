import MarkovEquilibrium.Tree

/-!
# Infinite tree summation by parts

The hypotheses are the explicit multiplier inequalities and complementary
products, together with absolute convergence of expenditure. The conclusion
is derived by an absolutely convergent double sum, not by an assumed
transversality or inner-optimality principle.
-/

noncomputable section
open scoped BigOperators
open Classical

namespace MarkovEquilibrium.InfiniteAdjoint
open Model Compatibility

variable {J : Type*} (T : RootedTree J)

def ancestorTerm (v : J → ℝ) (n k : J) : ℝ :=
  if T.Ancestor k n then v k else 0

theorem ancestorTerm_summable (v : J → ℝ) (n : J) :
    Summable (ancestorTerm T v n) := by
  apply summable_of_ne_finset_zero
    (s := (Finset.range (T.depth n + 1)).image (fun k => (T.parent^[k]) n))
  intro k hk
  unfold ancestorTerm
  split_ifs with ha
  · obtain ⟨i, hi, he⟩ := ha
    exact False.elim (hk (Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr (by omega), he⟩))
  · rfl

def ancestorTotal (v : J → ℝ) (n : J) : ℝ := ∑' k, ancestorTerm T v n k

theorem ancestorTotal_root (v : J → ℝ) :
    ancestorTotal T v T.root = v T.root := by
  simp only [ancestorTotal, ancestorTerm, ancestor_root_iff]
  rw [tsum_eq_single T.root]
  · simp
  · intro k hk
    simp [hk]

theorem ancestorTotal_edge (v : J → ℝ) (n : J) (hn : n ≠ T.root) :
    ancestorTotal T v n = v n + ancestorTotal T v (T.parent n) := by
  have he : ∀ k, ancestorTerm T v n k =
      (if k = n then v k else 0) + ancestorTerm T v (T.parent n) k := by
    intro k
    unfold ancestorTerm
    rw [ancestor_edge T hn]
    by_cases hk : k = n
    · subst k
      simp [not_ancestor_parent T hn]
    · simp [hk]
  unfold ancestorTotal
  simp_rw [he]
  rw [Summable.tsum_add]
  · congr 1
    rw [tsum_eq_single n]
    · simp
    · intro k hk
      simp [hk]
  · exact summable_of_ne_finset_zero (s := {n}) (by intro k hk; simp_all)
  · exact ancestorTerm_summable T v (T.parent n)

/-- Only strict descendants of `origin` contribute increments. -/
def localIncrement (q : J → ℝ) (origin n : J) : ℝ :=
  if n = origin then 0
  else if T.Ancestor origin n then q (T.parent n) - q n else 0

theorem localIncrement_root (q : J → ℝ) (origin : J) :
    localIncrement T q origin T.root = 0 := by
  by_cases h : origin = T.root
  · subst origin
    simp [localIncrement]
  · simp [localIncrement, Ne.symm h, ancestor_root_iff, h]

theorem ancestorTotal_localIncrement (q : J → ℝ) (origin n : J) :
    ancestorTotal T (localIncrement T q origin) n =
      if T.Ancestor origin n then q origin - q n else 0 := by
  have hi : ∀ k n, T.depth n = k →
      ancestorTotal T (localIncrement T q origin) n =
        if T.Ancestor origin n then q origin - q n else 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro n hd
      by_cases hn : n = T.root
      · subst n
        rw [ancestorTotal_root, localIncrement_root]
        by_cases hr : origin = T.root
        · simp [hr]
        · simp [ancestor_root_iff, hr]
      · rw [ancestorTotal_edge T _ n hn]
        have hp := T.depth_parent n hn
        rw [ih (T.depth (T.parent n)) (by omega) (T.parent n) rfl]
        by_cases hnr : n = origin
        · subst n
          simp [localIncrement, not_ancestor_parent T hn, ancestor_self]
        · have he : T.Ancestor origin n ↔ T.Ancestor origin (T.parent n) := by
            rw [ancestor_edge T hn]
            simp [Ne.symm hnr]
          by_cases ha : T.Ancestor origin (T.parent n)
          · simp [localIncrement, hnr, he, ha]
          · simp [localIncrement, hnr, he, ha]
  exact hi _ n rfl

theorem localIncrement_nonneg (q : J → ℝ)
    (hq : ∀ n, n ≠ T.root → q n ≤ q (T.parent n)) (origin n : J) :
    0 ≤ localIncrement T q origin n := by
  by_cases hn : n = T.root
  · subst n
    rw [localIncrement_root]
  · unfold localIncrement
    split_ifs
    · rfl
    · exact sub_nonneg.mpr (hq n hn)
    · rfl

theorem local_ancestorTotal_le (q : J → ℝ) (hqpos : ∀ n, 0 < q n)
    (origin n : J) :
    ancestorTotal T (localIncrement T q origin) n ≤ q origin := by
  rw [ancestorTotal_localIncrement]
  split_ifs
  · linarith [hqpos n]
  · exact (hqpos origin).le

theorem q_le_of_ancestor (q : J → ℝ)
    (hq : ∀ n, n ≠ T.root → q n ≤ q (T.parent n))
    {origin n : J} (ha : T.Ancestor origin n) : q n ≤ q origin := by
  have hnonneg : 0 ≤ ancestorTotal T (localIncrement T q origin) n := by
    apply tsum_nonneg
    intro k
    unfold ancestorTerm
    split_ifs
    · exact localIncrement_nonneg T q hq origin k
    · rfl
  rw [ancestorTotal_localIncrement, if_pos ha] at hnonneg
  linarith

theorem masked_summable (d : J → ℝ) (hd : Summable d) (origin : J) :
    Summable (fun n => if T.Ancestor origin n then d n else 0) := by
  apply Summable.of_norm_bounded (fun n => ‖d n‖) hd.norm
  intro n
  split_ifs
  · rfl
  · simp

/-- A local summation-by-parts identity on an infinite rooted tree. -/
theorem local_weighted_wealth (q d : J → ℝ)
    (hqpos : ∀ n, 0 < q n)
    (hq : ∀ n, n ≠ T.root → q n ≤ q (T.parent n))
    (hd : Summable d)
    (hcomp : ∀ n, n ≠ T.root →
      (q (T.parent n) - q n) *
        (∑' k, if T.Ancestor n k then d k else 0) = 0)
    (origin : J) :
    (Summable (fun n => if T.Ancestor origin n then q n * d n else 0)) ∧
    q origin * (∑' n, if T.Ancestor origin n then d n else 0) =
      ∑' n, if T.Ancestor origin n then q n * d n else 0 := by
  let v := localIncrement T q origin
  have hv : ∀ n, 0 ≤ v n := localIncrement_nonneg T q hq origin
  have hat : ∀ n k, 0 ≤ ancestorTerm T v n k := by
    intro n k
    unfold ancestorTerm
    split_ifs
    · exact hv k
    · rfl
  have hnorm : ∀ n k, ‖d n * ancestorTerm T v n k‖ =
      ‖d n‖ * ancestorTerm T v n k := by
    intro n k
    rw [norm_mul, Real.norm_of_nonneg (hat n k)]
  have hrows : ∀ n, Summable (fun k => ‖d n * ancestorTerm T v n k‖) := by
    intro n
    simp_rw [hnorm]
    exact (ancestorTerm_summable T v n).mul_left _
  have hrowsum : ∀ n, (∑' k, ‖d n * ancestorTerm T v n k‖) =
      ‖d n‖ * ancestorTotal T v n := by
    intro n
    simp_rw [hnorm]
    exact tsum_mul_left
  have hrowbound : ∀ n, (∑' k, ‖d n * ancestorTerm T v n k‖) ≤
      q origin * ‖d n‖ := by
    intro n
    rw [hrowsum, mul_comm (q origin)]
    exact mul_le_mul_of_nonneg_left (local_ancestorTotal_le T q hqpos origin n)
      (norm_nonneg _)
  have hdouble_norm : Summable
      (fun nk : J × J => ‖d nk.1 * ancestorTerm T v nk.1 nk.2‖) := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    refine ⟨hrows, ?_⟩
    exact Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun _ => norm_nonneg _))
      hrowbound (hd.norm.mul_left (q origin))
  have hdouble : Summable (fun nk : J × J => d nk.1 * ancestorTerm T v nk.1 nk.2) :=
    hdouble_norm.of_norm
  have hcol : ∀ k, (∑' n, d n * ancestorTerm T v n k) = 0 := by
    intro k
    have he : ∀ n, d n * ancestorTerm T v n k =
        v k * (if T.Ancestor k n then d n else 0) := by
      intro n
      unfold ancestorTerm
      split_ifs <;> ring
    simp_rw [he]
    rw [tsum_mul_left]
    by_cases hk : k = T.root
    · subst k
      simp [v, localIncrement_root]
    · unfold v localIncrement
      split_ifs
      · simp
      · exact hcomp k hk
      · simp
  have hzero : (∑' n, d n * ancestorTotal T v n) = 0 := by
    calc
      (∑' n, d n * ancestorTotal T v n) =
          ∑' n, ∑' k, d n * ancestorTerm T v n k := by
        apply tsum_congr
        intro n
        exact (tsum_mul_left).symm
      _ = ∑' k, ∑' n, d n * ancestorTerm T v n k := hdouble.tsum_comm.symm
      _ = 0 := by simp_rw [hcol]; simp
  have hw : Summable (fun n => if T.Ancestor origin n then q n * d n else 0) := by
    apply Summable.of_norm_bounded (fun n => q origin * ‖d n‖) (hd.norm.mul_left (q origin))
    intro n
    split_ifs with ha
    · rw [norm_mul, Real.norm_of_nonneg (hqpos n).le]
      exact mul_le_mul_of_nonneg_right (q_le_of_ancestor T q hq ha) (norm_nonneg _)
    · simpa only [norm_zero] using mul_nonneg (hqpos origin).le (norm_nonneg (d n))
  refine ⟨hw, ?_⟩
  have he : ∀ n, d n * ancestorTotal T v n =
      q origin * (if T.Ancestor origin n then d n else 0) -
        (if T.Ancestor origin n then q n * d n else 0) := by
    intro n
    rw [ancestorTotal_localIncrement]
    split_ifs <;> ring
  simp_rw [he] at hzero
  rw [Summable.tsum_sub ((masked_summable T d hd origin).mul_left _) hw,
    tsum_mul_left] at hzero
  linarith

end MarkovEquilibrium.InfiniteAdjoint
