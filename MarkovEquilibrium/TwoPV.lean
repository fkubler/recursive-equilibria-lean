import MarkovEquilibrium.ContinuationTails
import MarkovEquilibrium.UniformTightness

/-! Tree telescoping and transversality for the two-household construction.
Nonnegative aggregate accounting first gives summability, without assuming
that the recursively constructed wealths are actual present values. -/
noncomputable section
namespace MarkovEquilibrium.TwoPV
open Filter Set Model TreeProbability Continuation ContinuationAccounting ContinuationTails
open scoped Topology
open Classical
variable {S J H : Type*} [Fintype S] [Fintype H]
variable (M : Economy H S) (T : EventTree M J)

def prefixSet (v : J) (k : ℕ) := (Finset.range k).biUnion (generation M T v)

lemma sum_prefix (v : J) (f : J → ℝ) (k : ℕ) :
    (∑ n ∈ prefixSet M T v k, f n) =
      ∑ i ∈ Finset.range k, ∑ n ∈ generation M T v i, f n := by
  apply Finset.sum_biUnion
  intro _ _ _ _ h
  exact generations_disjoint M T v h

lemma mem_prefix (v : J) (k : ℕ) (n : J) :
    n ∈ prefixSet M T v k ↔ T.toRootedTree.Ancestor v n ∧ T.depth n < T.depth v+k := by
  unfold prefixSet
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨i,hi,hn⟩
    have h := (mem_generation_iff M T v n i).mp hn
    rw [Finset.mem_range] at hi
    exact ⟨⟨i, by omega, h.2⟩,by omega⟩
  · rintro ⟨ha,hd⟩
    exact ⟨_, Finset.mem_range.mpr (by
      have hn := (mem_generation_iff M T v n _).mp (ancestor_mem_generation M T ha)
      omega), ancestor_mem_generation M T ha⟩

theorem balance_sum (A f : J → ℝ) (h : ∀ n, A n = f n + ∑ m ∈ T.children n, A m)
    (v : J) (k : ℕ) :
    (∑ n ∈ prefixSet M T v k, f n) + (∑ n ∈ generation M T v k, A n) = A v := by
  rw [sum_prefix]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,add_assoc,generation_succ,Finset.sum_biUnion,
      ← Finset.sum_add_distrib]
    · simp_rw [← h]
      exact ih
    · intro n _ m _ hne
      exact children_disjoint M T hne

theorem summable_balance {A f : J → ℝ} (hA : ∀ n, 0 ≤ A n) (hf : ∀ n, 0 ≤ f n)
    (h : ∀ n, A n = f n + ∑ m ∈ T.children n, A m) : Summable f := by
  apply summable_of_sum_le hf (c := A T.root)
  intro I
  let k := I.sup T.depth + 1
  have hi : I ⊆ prefixSet M T T.root k := by
    intro n hn
    rw [mem_prefix,T.depth_root,zero_add]
    exact ⟨root_ancestor M T n,Nat.lt_succ_of_le (Finset.le_sup (f := T.depth) hn)⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hi (fun n _ _ => hf n)).trans
    ((le_add_of_nonneg_right (Finset.sum_nonneg (s := generation M T T.root k)
      (fun n _ => hA n))).trans_eq (balance_sum M T A f h T.root k))


theorem balance_value {A f : J → ℝ} (hA : ∀ n, 0 ≤ A n) (sA : Summable A) (sf : Summable f)
    (h : ∀ n, A n = f n + ∑ m ∈ T.children n, A m) (v : J) :
    subtreeFlow M T f v = A v := by
  have hg : Summable fun k => ∑ n ∈ generation M T v k, A n := by
    apply summable_of_sum_range_le (fun k => Finset.sum_nonneg fun n _ => hA n) (c := ∑' n, A n)
    intro k
    rw [←sum_prefix]
    exact sA.sum_le_tsum _ (fun n _ => hA n)
  have hp : Tendsto (fun k => ∑ n ∈ prefixSet M T v k, f n) atTop (𝓝 (subtreeFlow M T f v)) := by
    have ht : Tendsto (fun k => levelCutoff M T (T.depth v+k)) atTop atTop := by
      apply tendsto_atTop.2
      intro I
      filter_upwards [eventually_ge_atTop (I.sup T.depth+1)] with k hk
      intro n hn
      rw [mem_levelCutoff]
      have hdn := Finset.le_sup (f := T.depth) hn
      omega
    apply ((subtreeFlow_summable M T sf v).hasSum.comp ht).congr'
    apply Eventually.of_forall
    intro k
    dsimp only [Function.comp_apply]
    rw [← Finset.sum_filter]
    congr 1
    ext n
    rw [Finset.mem_filter,mem_levelCutoff,mem_prefix,and_comm]
  have ht := hp.add hg.tendsto_atTop_zero
  rw [add_zero] at ht
  exact tendsto_nhds_unique ht
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun k => (balance_sum M T A f h v k).symm)))

theorem sum_by_shock (n : J) (f : S → ℝ) :
    (∑ m ∈ T.children n, M.transition (T.shock n) (T.shock m) * f (T.shock m)) =
      ∑ s, M.transition (T.shock n) s * f s := by
  rw [← Finset.sum_image (f := fun s => M.transition (T.shock n) s * f s)
    (shock_injective_on_children M T n)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro s _ hs
  by_cases h : 0 < M.transition (T.shock n) s
  · obtain ⟨m,hm,_⟩ := T.successor n s h
    exact (hs (Finset.mem_image.mpr ⟨m,hm.1,hm.2⟩)).elim
  · rw [le_antisymm (le_of_not_gt h) (M.transition_nonneg _ _),zero_mul]

/-- A positive series has lower semicontinuous sum. If the sum of two such
series is continuous, both sums are continuous. -/
theorem continuous_part {X : Type*} [TopologicalSpace X] {f g : X → J → ℝ}
    (hf : ∀ x n, 0 ≤ f x n) (hg : ∀ x n, 0 ≤ g x n)
    (sf : ∀ x, Summable (f x)) (sg : ∀ x, Summable (g x))
    (cf : ∀ n, Continuous (fun x => f x n)) (cg : ∀ n, Continuous (fun x => g x n))
    (h : Continuous (fun x => (∑' n, f x n) + ∑' n, g x n)) :
    Continuous (fun x => ∑' n, f x n) := by
  have lower : ∀ (u : X → J → ℝ), (∀ x n, 0 ≤ u x n) → (∀ x, Summable (u x)) →
      (∀ n, Continuous (fun x => u x n)) →
      ∀ x b, b < ∑' n, u x n → ∀ᶠ y in 𝓝 x, b < ∑' n, u y n := by
    intro u hu su cu x b hb
    obtain ⟨I,hI⟩ := ((su x).hasSum.eventually (lt_mem_nhds hb)).exists
    have hc : Continuous (fun y => ∑ n ∈ I, u y n) :=
      continuous_finset_sum _ (fun n _ => cu n)
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hI)] with y hy
    exact lt_of_lt_of_le hy ((su y).sum_le_tsum _ (fun n _ => hu y n))
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_order.mpr
  refine ⟨lower f hf sf cf x,?_⟩
  intro b hb
  let δ := (b - ∑' n, f x n)/2
  have hδ : 0 < δ := by unfold δ; dsimp at hb; linarith
  filter_upwards [lower g hg sg cg x ((∑' n, g x n)-δ) (by linarith),
    h.continuousAt.eventually (gt_mem_nhds (show (∑' n, f x n) + ∑' n, g x n <
      (∑' n, f x n) + (∑' n, g x n) + δ by linarith))] with y hy hz
  dsimp only [δ] at *
  linarith
end MarkovEquilibrium.TwoPV
