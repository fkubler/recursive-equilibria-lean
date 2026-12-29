import MarkovEquilibrium.Revision.OneWealth
/-! Proposition 1, both directions. -/
noncomputable section
namespace MarkovEquilibrium.Revision.OneDirection
open Model TwoPath Regularity Impatient Classical Set
variable {S J : Type*} [Fintype S] [Countable J]
variable {M : Economy Bool S} {T : EventTree M J} {z : AllocationPrices Bool J}

def Landings (M : Economy Bool S) (T : EventTree M J) (z : AllocationPrices Bool J)
    (i : Bool) := {w | ∃ n, nodeWeights M T z (T.parent n) i < nodeWeights M T z n i ∧
      nodeWeights M T z n = w}

def pay (M : Economy Bool S) (T : EventTree M J) (z : AllocationPrices Bool J)
    (i : Bool) (w : Bool → ℝ) (t : S) :=
  g M i t (input w) + avg M (after M T z i w) t

variable (hz : CompetitiveEquilibrium M T z) (hm : Consistent M T z)
include hz

lemma moves (n : J) (i : Bool) :
    nodeWeights M T z (T.parent n) i < nodeWeights M T z n i ∨
    nodeWeights M T z (T.parent n) (!i) < nodeWeights M T z n (!i) ∨
    nodeWeights M T z (T.parent n) = nodeWeights M T z n := by
  have h := (ce_nodeWeights_valid_from_primitives M T hz n).2
  have hp := (ce_nodeWeights_valid_from_primitives M T hz (T.parent n)).2
  rw [Fintype.sum_bool] at h hp
  by_cases a : nodeWeights M T z (T.parent n) i < nodeWeights M T z n i
  · exact .inl a
  by_cases b : nodeWeights M T z (T.parent n) (!i) < nodeWeights M T z n (!i)
  · exact .inr (.inl b)
  refine .inr (.inr ?_)
  funext j
  cases i <;> cases j <;> simp only [Bool.not_true,Bool.not_false] at * <;> linarith

include hm

lemma pay_at (i : Bool) (n : J) :
    pay M T z i (nodeWeights M T z n) (T.shock n) = Z M T z i n := by
  rw [pay,input_eq hz,recursion hz hm]

def exits (M : Economy Bool S) (T : EventTree M J) (z : AllocationPrices Bool J)
    (i : Bool) : Set ℝ := insert 0
      ((fun p : S × (Bool → ℝ) => pay M T z i p.2 p.1) '' (univ ×ˢ Landings M T z (!i)))

lemma code (i : Bool) (w : Bool → ℝ) :
    ∃ p : S → Option ↥(exits M T z i), pay M T z i w =
      value M (fun s => (p s).map Subtype.val) (g M i) (input w) := by
  have one (t : S) : ∃ a : Option ↥(exits M T z i),
      (a.map Subtype.val).getD (pay M T z i w t) = after M T z i w t := by
    by_cases h : ∃ n, reducedState M T z n = (t,w)
    · obtain ⟨n,hn⟩ := h
      have hs : T.shock n = t := congrArg Prod.fst hn
      have hw : nodeWeights M T z (T.parent n) = w := congrArg Prod.snd hn
      subst t
      subst w
      rw [after_at hz hm]
      rcases moves hz n i with a|b|e
      · refine ⟨some ⟨0,mem_insert _ _⟩,?_⟩
        change 0 = Z M T z i n
        simp [Z,zero_on_rise M T hz i n a]
      · have hZ : Z M T z i n ∈ exits M T z i :=
          mem_insert_of_mem _ ⟨(T.shock n,nodeWeights M T z n),
            ⟨mem_univ _,n,b,rfl⟩,pay_at hz hm i n⟩
        exact ⟨some ⟨_,hZ⟩,rfl⟩
      · exact ⟨none,by change pay M T z i _ _ = _; rw [e,pay_at hz hm]⟩
    · exact ⟨some ⟨0,mem_insert _ _⟩,by simp [after,h]⟩
  choose p hp using one
  refine ⟨p,(balance _ _ _ _ _).mpr ?_⟩
  have he : eval (fun s => (p s).map Subtype.val) (pay M T z i w) = after M T z i w :=
    funext hp
  rw [he]
  exact fun _ => rfl


theorem landing_finite (i : Bool) (h : (Landings M T z (!i)).Finite) :
    (Landings M T z i).Finite := by
  have hn : (exits M T z i).Finite :=
    ((Set.finite_univ.prod h).image _).insert _
  letI := hn.fintype
  obtain ⟨K,hK,hk⟩ := k_compact hz
  let α := S → Option ↥(exits M T z i)
  let roots (p : α) (s : S) := {x ∈ K |
    value M (fun t => (p t).map Subtype.val) (g M i) x s = 0}
  have finite (p : α) (s : S) : (roots p s).Finite := by
    apply equation_finite M _ _ _ _ _ s hK
    · intro t x
      cases i
      · exact (analytic_flows (econ M) t x).1
      · exact (analytic_flows (econ M) t x).2
    · obtain ⟨L,_,hl⟩ := (econ M).cap_exists
      refine ⟨L,fun t x => ?_⟩
      cases i
      · exact (hl t x).1
      · exact (hl t x).2
    · cases i
      · exact (econ M).data.short₁
      · exact (econ M).data.short₂
  have hr : (⋃ (p : α) (s : S), roots p s).Finite :=
    finite_iUnion fun p => finite_iUnion (finite p)
  apply (hr.image (post M (T.shock T.root))).subset
  rintro _ ⟨n,hu,rfl⟩
  obtain ⟨p,hp⟩ := code hz hm i (nodeWeights M T z n)
  rw [input_eq hz] at hp
  refine ⟨k M T z n,mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨T.shock n,hk n,?_⟩⟩,
    (post_eq hz n _).symm⟩
  rw [← hp,pay_at hz hm]
  simp [Z,zero_on_rise M T hz i n hu]

/-- Proposition 1. Choose i = false for finitely many upward destinations
and i = true for finitely many downward destinations. -/
theorem proposition1 (i : Bool) (h : (Landings M T z i).Finite) :
    (Support M T z).Finite := by
  have hh := landing_finite hz hm (!i) (by simpa)
  refine ((h.union hh).insert (nodeWeights M T z T.root)).subset ?_
  rintro _ ⟨n,rfl⟩
  suffices ∀ d : ℕ, ∀ m, T.depth m ≤ d → nodeWeights M T z m ∈
      insert (nodeWeights M T z T.root) (Landings M T z i ∪ Landings M T z (!i)) from
    this _ n le_rfl
  intro d
  induction d with
  | zero =>
    intro m hd
    rw [T.depth_eq_zero m (by omega)]
    exact mem_insert _ _
  | succ d ih =>
    intro m hd
    by_cases he : m = T.root
    · rw [he]
      exact mem_insert _ _
    rcases moves hz m i with a|b|e
    · exact mem_insert_of_mem _ (.inl ⟨m,a,rfl⟩)
    · exact mem_insert_of_mem _ (.inr ⟨m,b,rfl⟩)
    · rw [← e]
      exact ih _ (by have := T.depth_parent m he; omega)

omit hz hm in
theorem proposition1_paper (he : PaperCE.Equilibrium M T z)
    (markov : ∃ C : S × (Bool → ℝ) → Bool → ℝ,
      ∀ n i, C (reducedState M T z n) i = z.consumption i n)
    (h : (Landings M T z false).Finite ∨ (Landings M T z true).Finite) :
    (Support M T z).Finite := by
  obtain ⟨C,hC⟩ := markov
  have hm' : Consistent M T z := by
    intro n m hnm i
    rw [← hC,← hC,hnm]
  have he' := (PaperCE.equilibrium_iff M T).mp he
  exact h.elim (proposition1 he' hm' false) (proposition1 he' hm' true)

end MarkovEquilibrium.Revision.OneDirection
