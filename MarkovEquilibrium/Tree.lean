import MarkovEquilibrium.Model

namespace MarkovEquilibrium.Compatibility
open Model

section Tree
variable {J : Type*} (T : RootedTree J)

theorem ancestor_self (n : J) : T.Ancestor n n := by
  exact ⟨0, Nat.zero_le _, rfl⟩

theorem parent_ne_self {n : J} (hn : n ≠ T.root) : T.parent n ≠ n := by
  intro he
  have hd := T.depth_parent n hn
  rw [he] at hd
  omega

theorem depth_parent_le (n : J) : T.depth (T.parent n) ≤ T.depth n := by
  by_cases hn : n = T.root
  · simp [hn, T.parent_root]
  · have hd := T.depth_parent n hn
    omega

theorem depth_iterate_le (k : ℕ) (n : J) : T.depth ((T.parent^[k]) n) ≤ T.depth n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (depth_parent_le T _).trans ih

theorem ancestor_depth {v n : J} (h : T.Ancestor v n) : T.depth v ≤ T.depth n := by
  obtain ⟨k, _, he⟩ := h
  simpa only [he] using depth_iterate_le T k n

theorem not_ancestor_parent {n : J} (hn : n ≠ T.root) :
    ¬ T.Ancestor n (T.parent n) := by
  intro ha
  have hle := ancestor_depth T ha
  have hd := T.depth_parent n hn
  omega

theorem ancestor_edge {v n : J} (hn : n ≠ T.root) :
    T.Ancestor v n ↔ v = n ∨ T.Ancestor v (T.parent n) := by
  constructor
  · rintro ⟨k, hk, he⟩
    cases k with
    | zero => exact Or.inl he.symm
    | succ k =>
      right
      refine ⟨k, ?_, ?_⟩
      · have hd := T.depth_parent n hn
        omega
      · simpa only [Function.iterate_succ_apply] using he
  · rintro (rfl | ⟨k, hk, he⟩)
    · exact ancestor_self T _
    · refine ⟨k + 1, ?_, ?_⟩
      · have hd := T.depth_parent n hn
        omega
      · simpa only [Function.iterate_succ_apply] using he

theorem ancestor_root_iff (v : J) : T.Ancestor v T.root ↔ v = T.root := by
  constructor
  · rintro ⟨k, hk, he⟩
    have hk0 : k = 0 := by simpa [T.depth_root] using hk
    simpa [hk0] using he.symm
  · rintro rfl
    exact ancestor_self T _

end Tree

end MarkovEquilibrium.Compatibility
