import MarkovEquilibrium.TwoTheorem
import MarkovEquilibrium.Revision.Support

/-!
Appendix C.1. Counting interval paths, Lemma 10 and Theorem 5(b).
The economic conclusion uses the signed-budget equilibrium of the original project.
-/
noncomputable section
namespace MarkovEquilibrium.Revision
open Model TwoAcyclic TwoPath Statements Set
variable {S J H : Type*} [Fintype S] [Fintype H]

section Counting
variable (M : Economy H S) (T : EventTree M J) (x : J → ℝ)

/-- Besides the root, only the destinations of strict changes have to be counted. -/
theorem count_targets (F : Finset ℝ)
    (change : ∀ n, x n ≠ x (T.parent n) → x n ∈ F) :
    ∃ G : Finset ℝ, G.card ≤ F.card + 1 ∧ ∀ n, x n ∈ G := by
  classical
  refine ⟨insert (x T.root) F, Finset.card_insert_le _ _, ?_⟩
  let rec walk (n : J) : x n ∈ insert (x T.root) F := by
    by_cases hr : n = T.root
    · rw [hr]
      exact Finset.mem_insert_self _ _
    by_cases he : x n = x (T.parent n)
    · rw [he]
      exact walk (T.parent n)
    · exact Finset.mem_insert_of_mem (change n he)
  termination_by T.depth n
  decreasing_by have := T.depth_parent n hr; omega
  exact walk

variable (a b : S → ℝ)

/-- A rise never ends at a globally smallest lower endpoint. The
dual assertion holds for falls. Neither argument uses transition positivity. -/
theorem clamp_targets (hab : ∀ s, a s ≤ b s)
    (step : ∀ n, x n = clamp (a (T.shock n)) (b (T.shock n)) (x (T.parent n))) :
    ∃ A B : Finset ℝ, A.card ≤ Fintype.card S - 1 ∧ B.card ≤ Fintype.card S - 1 ∧
      (∀ n, x (T.parent n) < x n → x n ∈ A) ∧
      (∀ n, x n < x (T.parent n) → x n ∈ B) := by
  classical
  letI : Nonempty S := ⟨T.shock T.root⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have mem (n : J) : x n ∈ Icc (a (T.shock n)) (b (T.shock n)) := by
    rw [step n]
    exact clamp_mem (hab _) _
  refine ⟨(Finset.univ.erase i).image a, (Finset.univ.erase j).image b,
    Finset.card_image_le.trans ?_, Finset.card_image_le.trans ?_, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hi, Finset.card_univ]
  · rw [Finset.card_erase_of_mem hj, Finset.card_univ]
  · intro n h
    have ha : x n = a (T.shock n) := (step n).trans (clamp_up (h.trans_eq (step n)))
    have hn : T.shock n ≠ i := by
      intro e
      rw [e] at ha
      exact (not_lt.mpr ((hmin _ (Finset.mem_univ _)).trans (mem (T.parent n)).1))
        (h.trans_eq ha)
    exact Finset.mem_image.mpr ⟨_, Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩, ha.symm⟩
  · intro n h
    have hb : x n = b (T.shock n) :=
      (step n).trans (clamp_down (hab _) ((step n).symm.trans_lt h))
    have hn : T.shock n ≠ j := by
      intro e
      rw [e] at hb
      exact (not_lt.mpr ((mem (T.parent n)).2.trans (hmax _ (Finset.mem_univ _))))
        (hb.symm.trans_lt h)
    exact Finset.mem_image.mpr ⟨_, Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩, hb.symm⟩

/-- Lemma 10, general support bound. The parent of the root is the root. -/
theorem clamp_count (M : Economy H S) (T : EventTree M J) (a b : S → ℝ) (x : J → ℝ)
    (hab : ∀ s, a s ≤ b s)
    (step : ∀ n, x n = clamp (a (T.shock n)) (b (T.shock n)) (x (T.parent n))) :
    ∃ F : Finset ℝ, F.card ≤ 2 * Fintype.card S - 1 ∧ ∀ n, x n ∈ F := by
  classical
  letI : Nonempty S := ⟨T.shock T.root⟩
  obtain ⟨A,B,ha,hb,up,dn⟩ := clamp_targets M T x a b hab step
  have hit : ∀ n, x n ≠ x (T.parent n) → x n ∈ A ∪ B := by
    intro n h
    rcases lt_or_gt_of_ne h with h | h
    · exact Finset.mem_union.mpr (.inr (dn n h))
    · exact Finset.mem_union.mpr (.inl (up n h))
  obtain ⟨F,hF,mem⟩ := count_targets M T x _ hit
  have := Finset.card_union_le A B
  have hp : 0 < Fintype.card S := Fintype.card_pos
  exact ⟨F, by omega, mem⟩

/-- Lemma 10, improved bound when all intervals share a point. -/
theorem common_count (hab : ∀ s, a s ≤ b s)
    (step : ∀ n, x n = clamp (a (T.shock n)) (b (T.shock n)) (x (T.parent n)))
    {k : ℝ} (common : ∀ s, k ∈ Icc (a s) (b s)) :
    ∃ F : Finset ℝ, F.card ≤ Fintype.card S ∧ ∀ n, x n ∈ F := by
  letI : Nonempty S := ⟨T.shock T.root⟩
  have hp : 0 < Fintype.card S := Fintype.card_pos
  obtain ⟨A,B,ha,hb,up,dn⟩ := clamp_targets M T x a b hab step
  rcases le_total (x T.root) k with h | h
  · let rec bound (n : J) : x n ≤ k := by
      by_cases hr : n = T.root
      · rw [hr]
        exact h
      rw [step n]
      exact max_le (common _).1 ((min_le_right _ _).trans (bound (T.parent n)))
    termination_by T.depth n
    decreasing_by have := T.depth_parent n hr; omega
    have hit : ∀ n, x n ≠ x (T.parent n) → x n ∈ A := by
      intro n ne
      apply up n
      apply lt_of_le_of_ne _ (Ne.symm ne)
      rw [step n]
      exact le_max_of_le_right (le_min ((bound _).trans (common _).2) le_rfl)
    obtain ⟨F,hF,mem⟩ := count_targets M T x _ hit
    exact ⟨F, by omega, mem⟩
  · let rec lower_bound (n : J) : k ≤ x n := by
      by_cases hr : n = T.root
      · rw [hr]
        exact h
      rw [step n]
      exact le_max_of_le_right (le_min (common _).2 (lower_bound (T.parent n)))
    termination_by T.depth n
    decreasing_by have := T.depth_parent n hr; omega
    have hit : ∀ n, x n ≠ x (T.parent n) → x n ∈ B := by
      intro n ne
      apply dn n
      apply lt_of_le_of_ne _ ne
      rw [step n]
      exact max_le ((common _).1.trans (lower_bound _)) (min_le_right _ _)
    obtain ⟨F,hF,mem⟩ := count_targets M T x _ hit
    exact ⟨F, by omega, mem⟩

end Counting

section Equilibrium
variable (M : Economy Bool S) (T : EventTree M J) (B : S → Band)

/-- Normalization cancels the shock-specific scale of marginal utility. -/
theorem post_independent (s t : S) (k : ℝ) : post M s k = post M t k := by
  let a := m M true s k / m M true t k
  have ha : 0 < a := div_pos (m_pos M _ _ _) (m_pos M _ _ _)
  have eq : (fun h => m M h s k) = fun h => a * m M h t k := by
    have h : a * m M true t k = m M true s k :=
      div_mul_cancel₀ _ (m_pos M _ _ _).ne'
    funext i
    cases i
    · rw [m_ratio M s, m_ratio M t, mul_left_comm a, h]
    · exact h.symm
  unfold post
  rw [eq, Restriction.normalizedInverse_scale _ ha.ne']

theorem plan_support (x : ℝ) {r : ℕ}
    (h : ∃ F : Finset ℝ, F.card ≤ r ∧ ∀ n, K M T B x n ∈ F) :
    SupportBound M T (plan M T B x) r := by
  classical
  obtain ⟨F,hF,hk⟩ := h
  refine ⟨F.image (post M (T.shock T.root)), Finset.card_image_le.trans hF, ?_⟩
  intro n
  rw [plan_weight, post_independent M (T.shock n) (T.shock T.root)]
  exact Finset.mem_image_of_mem _ (hk n)

theorem K_step (x : ℝ) (n : J) :
    K M T B x n = clamp (B (T.shock n)).a (B (T.shock n)).b (K M T B x (T.parent n)) := by
  by_cases h : n = T.root
  · rw [h,T.parent_root]
    exact (K_fixed M T B x _).symm
  exact K_edge M T B x h

variable [Countable J] [TopologicalSpace S] [DiscreteTopology S]

/-- An equilibrium with a continuous valid policy and at most r distinct
normalized weight vectors on its actual event tree. -/
def FiniteMarkov (r : ℕ) : Prop :=
  ∃ P, Continuous P ∧ (∀ y, ValidObservation (P y)) ∧
    ∃ z, PaperCE.Equilibrium M T z ∧ Represents M T P z ∧ SupportBound M T z r

/-- Lemma 10 for the stationary band representation. The policy is the one
specified by B, including when the initial ratio is an endpoint. -/
theorem lemma10 (sol : ∀ s, (econ M).data.Solves s B) :
    ∃ z, PaperCE.Equilibrium M T z ∧ Represents M T (policy M B) z ∧
      SupportBound M T z (2 * Fintype.card S - 1) ∧
      ((∃ k, ∀ s, k ∈ Icc (B s).a (B s).b) → SupportBound M T z (Fintype.card S)) := by
  obtain ⟨x,hx⟩ := equilibrium M T B sol
  refine ⟨_, hx, represents_policy M T B x, plan_support M T B x
    (clamp_count M T (fun s => (B s).a) (fun s => (B s).b) _ (fun s => (B s).lt.le)
      (K_step M T B x)), ?_⟩
  rintro ⟨k,hk⟩
  exact plan_support M T B x (common_count M T _ (fun s => (B s).a) (fun s => (B s).b)
    (fun s => (B s).lt.le) (K_step M T B x) hk)

theorem finite_of_bands (sol : ∀ s, (econ M).data.Solves s B) :
    FiniteMarkov M T (2 * Fintype.card S - 1) := by
  obtain ⟨z,hz,hr,hf,_⟩ := lemma10 M T B sol
  exact ⟨_,policy_cont M B, valid_policy M B, z,hz,hr,hf⟩

theorem finite_of_common (sol : ∀ s, (econ M).data.Solves s B)
    (common : ∃ k, ∀ s, k ∈ Icc (B s).a (B s).b) :
    FiniteMarkov M T (Fintype.card S) := by
  obtain ⟨z,hz,hr,_,hf⟩ := lemma10 M T B sol
  exact ⟨_,policy_cont M B, valid_policy M B, z,hz,hr,hf common⟩

/-- Theorem 5(b) under condition (14). -/
theorem theorem5b (test : Test M) : FiniteMarkov M T (2 * Fintype.card S - 1) := by
  letI : Nonempty S := ⟨T.shock T.root⟩
  obtain ⟨B,sol⟩ := (econ M).selection M.transition_sum test
  exact finite_of_bands M T B sol

/-- Theorem 5(b) under (18), including the endpoint signs in Remark 1. -/
theorem theorem5b_floor {l u M₁ M₂ : ℝ} (lu : l < u) (hm : 0 ≤ M₁ ∧ 0 ≤ M₂)
    (hcap : ∀ s k, (econ M).g₁ s k ≤ (1-M.beta)*M₁ ∧ (econ M).g₂ s k ≤ (1-M.beta)*M₂)
    (low : ∀ s, (econ M).g₁ s l + M.beta*M₁ < 0)
    (high : ∀ s, (econ M).g₂ s u + M.beta*M₂ < 0)
    {η : ℝ → ℝ} (cη : ContinuousOn η (Icc l u))
    (bη : ∀ k ∈ Icc l u, η k ∈ Icc (0:ℝ) 1)
    (signs : (econ M).FloorSigns (Icc l u) η) :
    FiniteMarkov M T (2 * Fintype.card S - 1) := by
  letI : Nonempty S := ⟨T.shock T.root⟩
  have hc : Continuous (η ∘ clamp l u) :=
    cη.comp_continuous (clamp_continuous l u) (clamp_mem lu.le)
  have hs : (econ M).FloorSigns (Icc l u) (η ∘ clamp l u) := by
    intro s k hk
    simp only [Function.comp_apply,clamp_fixed hk]
    exact signs s k hk
  obtain ⟨ψ,φ,_,_,hp,hψ,hφ,hg⟩ := (econ M).local_factors (convex_Icc _ _) hc
    (fun k => bη _ (clamp_mem lu.le k)) hs
  obtain ⟨B,sol⟩ := (econ M).selection_local M.transition_sum lu hm hcap low high hp hψ hφ
    (fun s => (hg s).2)
  exact finite_of_bands M T B sol

end Equilibrium
end MarkovEquilibrium.Revision
