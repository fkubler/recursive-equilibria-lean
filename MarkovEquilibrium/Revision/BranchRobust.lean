import MarkovEquilibrium.Revision.BranchClones
import MarkovEquilibrium.Revision.StableRobust

/-!
# Theorem 4, including robustness, from the finite post-root construction

The data assumption concerns only the three-date markets. It is independent
of κ and of the number of households in the cloned economy. 
-/
noncomputable section
namespace MarkovEquilibrium.Revision.Branches
open Model Branch Stable
set_option maxHeartbeats 1200000

lemma robust_branch {H : Type*} [Fintype H] [Nonempty H]
    {M : Economy H Shock} {T : EventTree M Node}
    (ht : T.toRootedTree = arbo) (hs : T.shock = which)
    (h : ∀ z, PaperCE.Equilibrium M T z →
      (∀ i j, 0 < infiniteWealth M T j z.price (z.consumption j) (path i 0)) ∧
      (∃ j, z.consumption j (path true 1) ≠ z.consumption j (path false 1))) :
    Robust M (T.shock T.root) := by
  have ht₀ (i : Bool) : path i 0 ∈ T.children T.root := by
    rw [T.child_iff,ht]
    exact ⟨path_ne i 0,parent_start i⟩
  have ht₁ (i : Bool) : path i 1 ∈ T.children (path i 0) := by
    rw [T.child_iff,ht]
    exact ⟨path_ne i 1,parent_path i 0⟩
  refine robust_of_strict (ht₀ true) (ht₀ false) (ht₁ true) (ht₁ false) ?_ ?_
  · rw [hs]
    rfl
  intro z hz
  exact ⟨(h z hz).1 true,(h z hz).1 false,(h z hz).2⟩

/-- All conclusions in Theorem 4 given (N) and the promised post-root
shares. This does not assume existence or uniqueness of any equilibrium
in the infinite economy. -/
theorem theorem4_conditional [P : Data] (hn : ConditionN) (n : ℕ) (h : 3 ≤ n)
    {ι : ℝ} (hι : 0 ≤ ι) (hi : ι < (1 - 2/P.γ)^2)
    (hd : ∀ i t, ι < d i t / supply i t) :
    ∃ (N : Economy (Fin n) Shock) (U : EventTree N Node) (κ : ℝ),
      0 < κ ∧ (∀ j, N.gamma j = P.γ) ∧
      (∀ s, ι < N.slack s / N.resources s) ∧ Counterexample N U κ ∧
      U.toRootedTree = arbo ∧ U.shock = which ∧ N.transition = prob ∧
      Robust N (U.shock U.root) := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨N,U,κ,hκ,hg,hp,hce,ht,hs,hp'⟩ := theorem4_given_branches hn n h hι hi hd
  exact ⟨N,U,κ,hκ,hg,hp,hce,ht,hs,hp',robust_branch ht hs hce.2.2⟩

end MarkovEquilibrium.Revision.Branches
