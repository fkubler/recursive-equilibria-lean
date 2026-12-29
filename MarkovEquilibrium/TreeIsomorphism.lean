import MarkovEquilibrium.Restriction

/-!
# Markov event-tree isomorphism and transport of continuation problems

The primitive transition rule and unique successor at each feasible shock
determine an event tree, up to a probability- and shock-preserving bijection,
once its root shock is fixed.
-/

noncomputable section
open scoped BigOperators

namespace MarkovEquilibrium.TreeIsomorphism
open Model Continuation Compatibility Restriction

variable {H S J K : Type*} [Fintype H] [Fintype S] [Countable J] [Countable K]
variable (M : Economy H S) (T : EventTree M J) (U : EventTree M K)

/-- Equality of the finite shock history, with the root repeated after
the actual history ends. -/
def SameHistory (n : J) (m : K) : Prop :=
  T.depth n = U.depth m ∧
    ∀ k : ℕ, T.shock ((T.parent^[k]) n) = U.shock ((U.parent^[k]) m)

theorem sameHistory_symm {n : J} {m : K} (h : SameHistory M T U n m) :
    SameHistory M U T m n := ⟨h.1.symm, fun k => (h.2 k).symm⟩

theorem sameHistory_shock {n : J} {m : K} (h : SameHistory M T U n m) :
    T.shock n = U.shock m := by simpa using h.2 0

theorem sameHistory_parent {n : J} {m : K} (h : SameHistory M T U n m) :
    SameHistory M T U (T.parent n) (U.parent m) := by
  constructor
  · rw [TreeProbability.depth_parent M T, TreeProbability.depth_parent M U, h.1]
  · intro k
    simpa only [Function.iterate_succ_apply] using h.2 (k + 1)

theorem sameHistory_existsUnique (hroot : T.shock T.root = U.shock U.root) (n : J) :
    ∃! m, SameHistory M T U n m := by
  have hall : ∀ d : ℕ, ∀ n : J, T.depth n = d → ∃! m, SameHistory M T U n m := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro n hnd
      by_cases hnroot : n = T.root
      · subst n
        refine ⟨U.root, ⟨by rw [T.depth_root, U.depth_root], ?_⟩, ?_⟩
        · intro k
          simpa only [Function.iterate_fixed T.parent_root k,
            Function.iterate_fixed U.parent_root k] using hroot
        · intro m hm
          exact U.depth_eq_zero m (by simpa [T.depth_root] using hm.1.symm)
      · have hd := T.depth_parent n hnroot
        obtain ⟨r, hr, hru⟩ := ih (T.depth (T.parent n)) (by omega) (T.parent n) rfl
        have hchild : n ∈ T.children (T.parent n) :=
          (T.child_iff (T.parent n) n).mpr ⟨hnroot, rfl⟩
        have htransition := TreeProbability.child_transition_pos M T hchild
        rw [sameHistory_shock M T U hr] at htransition
        obtain ⟨m, ⟨hmchild, hmshock⟩, hmu⟩ := U.successor r (T.shock n) htransition
        obtain ⟨hmroot, hmparent⟩ := (U.child_iff r m).mp hmchild
        have hdm := U.depth_parent m hmroot
        refine ⟨m, ⟨?_, ?_⟩, ?_⟩
        · rw [hmparent] at hdm
          have hrdepth := hr.1
          omega
        · intro k
          cases k with
          | zero => exact hmshock.symm
          | succ k =>
            simp only [Function.iterate_succ_apply, hmparent]
            exact hr.2 k
        · intro m' hm'
          have hmroot' : m' ≠ U.root := by
            intro he
            have hz := hm'.1
            rw [he, U.depth_root] at hz
            exact hnroot (T.depth_eq_zero n hz)
          have hmatch := sameHistory_parent M T U hm'
          have hp : U.parent m' = r := hru _ hmatch
          apply hmu m'
          exact ⟨(U.child_iff r m').mpr ⟨hmroot', hp⟩,
            (sameHistory_shock M T U hm').symm⟩
  exact hall (T.depth n) n rfl

def historyMap (hroot : T.shock T.root = U.shock U.root) (n : J) : K :=
  Classical.choose (sameHistory_existsUnique M T U hroot n)

theorem historyMap_spec (hroot : T.shock T.root = U.shock U.root) (n : J) :
    SameHistory M T U n (historyMap M T U hroot n) :=
  (Classical.choose_spec (sameHistory_existsUnique M T U hroot n)).1

def historyEquiv (hroot : T.shock T.root = U.shock U.root) : J ≃ K where
  toFun := historyMap M T U hroot
  invFun := historyMap M U T hroot.symm
  left_inv n := (sameHistory_existsUnique M U T hroot.symm _).unique
    (historyMap_spec M U T hroot.symm _) (sameHistory_symm M T U (historyMap_spec M T U hroot n))
  right_inv m := (sameHistory_existsUnique M T U hroot _).unique
    (historyMap_spec M T U hroot _) (sameHistory_symm M U T (historyMap_spec M U T hroot.symm m))

theorem historyEquiv_root (hroot : T.shock T.root = U.shock U.root) :
    historyEquiv M T U hroot T.root = U.root := by
  apply U.depth_eq_zero
  have he := (historyMap_spec M T U hroot T.root).1.symm
  simpa [T.depth_root] using he

theorem historyEquiv_parent (hroot : T.shock T.root = U.shock U.root) (n : J) :
    historyEquiv M T U hroot (T.parent n) = U.parent (historyEquiv M T U hroot n) :=
  (sameHistory_existsUnique M T U hroot (T.parent n)).unique
    (historyMap_spec M T U hroot _) (sameHistory_parent M T U (historyMap_spec M T U hroot n))

theorem sameHistory_probability {n : J} {m : K} (h : SameHistory M T U n m) :
    T.probability n = U.probability m := by
  have hall : ∀ d : ℕ, ∀ n : J, T.depth n = d → ∀ m : K,
      SameHistory M T U n m → T.probability n = U.probability m := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro n hnd m hm
      by_cases hnroot : n = T.root
      · subst n
        have hmroot : m = U.root := U.depth_eq_zero m (by simpa [T.depth_root] using hm.1.symm)
        rw [hmroot, T.probability_root, U.probability_root]
      · have hmroot : m ≠ U.root := by
          intro he
          have hz := hm.1
          rw [he, U.depth_root] at hz
          exact hnroot (T.depth_eq_zero n hz)
        have hd := T.depth_parent n hnroot
        have hp := sameHistory_parent M T U hm
        have hprob := ih (T.depth (T.parent n)) (by omega) (T.parent n) rfl (U.parent m) hp
        rw [T.child_probability (T.parent n) n ((T.child_iff _ _).mpr ⟨hnroot, rfl⟩),
          U.child_probability (U.parent m) m ((U.child_iff _ _).mpr ⟨hmroot, rfl⟩),
          hprob, sameHistory_shock M T U hp, sameHistory_shock M T U hm]
  exact hall (T.depth n) n rfl m h

structure EventTreeIso where
  equiv : J ≃ K
  root : equiv T.root = U.root
  parent : ∀ n, equiv (T.parent n) = U.parent (equiv n)
  depth : ∀ n, T.depth n = U.depth (equiv n)
  shock : ∀ n, T.shock n = U.shock (equiv n)
  probability : ∀ n, T.probability n = U.probability (equiv n)

/-- The isomorphism is constructed from the Markov transition primitives;
it is not an extra assumption about two continuation trees. -/
def eventTreeIso (hroot : T.shock T.root = U.shock U.root) : EventTreeIso M T U where
  equiv := historyEquiv M T U hroot
  root := historyEquiv_root M T U hroot
  parent := historyEquiv_parent M T U hroot
  depth n := (historyMap_spec M T U hroot n).1
  shock n := sameHistory_shock M T U (historyMap_spec M T U hroot n)
  probability n := sameHistory_probability M T U (historyMap_spec M T U hroot n)

section Transport
variable (E : EventTreeIso M T U)

theorem iso_iterate (k : ℕ) (n : J) :
    E.equiv ((T.parent^[k]) n) = (U.parent^[k]) (E.equiv n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', E.parent, ih]

theorem iso_ancestor_iff (v n : J) :
    T.toRootedTree.Ancestor v n ↔ U.toRootedTree.Ancestor (E.equiv v) (E.equiv n) := by
  constructor
  · rintro ⟨k, hk, he⟩
    refine ⟨k, by rw [← E.depth]; exact hk, ?_⟩
    rw [← iso_iterate M T U E k n, he]
  · rintro ⟨k, hk, he⟩
    refine ⟨k, by rw [E.depth]; exact hk, ?_⟩
    apply E.equiv.injective
    rw [iso_iterate M T U E k n, he]

theorem iso_root_iff (n : J) : E.equiv n = U.root ↔ n = T.root := by
  rw [← E.root]
  exact E.equiv.injective.eq_iff

theorem iso_discountProbability (n : J) :
    discountProbability M T n = discountProbability M U (E.equiv n) := by
  simp only [discountProbability, E.depth, E.probability]

def pullbackAllocation (z : AllocationPrices H K) : AllocationPrices H J where
  price n := z.price (E.equiv n)
  consumption h n := z.consumption h (E.equiv n)

theorem pullback_nodeQ (z : AllocationPrices H K) (n : J) (h : H) :
    nodeQ M T (pullbackAllocation M T U E z) n h = nodeQ M U z (E.equiv n) h := by
  unfold nodeQ utilityWeight
  rw [iso_discountProbability M T U E n, E.shock n]
  rfl

theorem pullback_incomingQ (μ : H → ℝ) (z : AllocationPrices H K) (n : J) (h : H) :
    incomingQ M T μ (pullbackAllocation M T U E z) h n = incomingQ M U μ z h (E.equiv n) := by
  classical
  unfold incomingQ
  by_cases hn : n = T.root
  · simp [hn, E.root]
  · have hn' : E.equiv n ≠ U.root := fun he => hn ((iso_root_iff M T U E n).mp he)
    simp only [if_neg hn, if_neg hn', pullback_nodeQ M T U E, E.parent]

theorem pullback_wealth (z : AllocationPrices H K) (h : H) (v : J) :
    infiniteWealth M T h (pullbackAllocation M T U E z).price
      ((pullbackAllocation M T U E z).consumption h) v =
      infiniteWealth M U h z.price (z.consumption h) (E.equiv v) := by
  classical
  unfold infiniteWealth
  simp_rw [iso_ancestor_iff M T U E]
  change (∑' n : J, if U.toRootedTree.Ancestor (E.equiv v) (E.equiv n) then
    z.price (E.equiv n) * (z.consumption h (E.equiv n) - M.floor h (T.shock n)) else 0) = _
  simp_rw [E.shock]
  exact E.equiv.tsum_eq (fun m => if U.toRootedTree.Ancestor (E.equiv v) m then
    z.price m * (z.consumption h m - M.floor h (U.shock m)) else 0)

theorem pullback_innerConfiguration {μ : H → ℝ} {z : AllocationPrices H K}
    (hz : InnerConfiguration M U μ z) :
    InnerConfiguration M T μ (pullbackAllocation M T U E z) := by
  refine ⟨hz.mu_pos, fun n => hz.price_pos (E.equiv n),
    fun h n => hz.consumption_pos h (E.equiv n), ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    change (∑ h, z.consumption h (E.equiv n)) = M.resources (T.shock n)
    rw [E.shock]
    exact hz.clearing _
  · change Summable (fun n => z.price (E.equiv n) * M.resources (T.shock n))
    simp_rw [E.shock]
    exact hz.finite_present_value.comp_injective E.equiv.injective
  · intro h n
    rw [pullback_wealth M T U E]
    exact hz.wealth_nonneg h _
  · intro h n
    rw [pullback_nodeQ M T U E, pullback_incomingQ M T U E]
    exact hz.multiplier_drop h _
  · intro h n
    rw [pullback_nodeQ M T U E, pullback_incomingQ M T U E, pullback_wealth M T U E]
    exact hz.complementarity h _

theorem pullback_nodeWeights (z : AllocationPrices H K) (n : J) :
    nodeWeights M T (pullbackAllocation M T U E z) n = nodeWeights M U z (E.equiv n) := by
  unfold nodeWeights
  have he : nodeQ M T (pullbackAllocation M T U E z) n = nodeQ M U z (E.equiv n) :=
    funext (pullback_nodeQ M T U E z n)
  rw [he]

theorem pullback_observation (z : AllocationPrices H K) (n : J) :
    observation M T (pullbackAllocation M T U E z) n = observation M U z (E.equiv n) := by
  unfold observation
  rw [pullback_nodeWeights M T U E z n]
  rfl

end Transport

section CanonicalRestriction
variable [Nonempty H]

/-- A normalized continuation, expressed on any reference event tree having
the same current shock. The reference tree does not depend on past history. -/
def normalizedRestrictionTo (z : AllocationPrices H J) (origin : J)
    (hshock : U.shock U.root = T.shock origin) : AllocationPrices H K :=
  pullbackAllocation M U (descendantTree M T origin)
    (eventTreeIso M U (descendantTree M T origin) hshock)
    (restrictedAllocation M T origin (∑ h, (nodeQ M T z (T.parent origin) h)⁻¹) z)

/-- This is the CE-to-inner-problem bridge on a fixed reference tree.
Its sole economic hypothesis is `CompetitiveEquilibrium`. -/
theorem ce_normalizedRestrictionTo_inner {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (origin : J)
    (hshock : U.shock U.root = T.shock origin) :
    InnerConfiguration M U (fun h => (nodeWeights M T z (T.parent origin) h)⁻¹)
      (normalizedRestrictionTo M T U z origin hshock) :=
  pullback_innerConfiguration M U (descendantTree M T origin)
    (eventTreeIso M U (descendantTree M T origin) hshock)
    (ce_subtree_innerConfiguration_normalized M T hz origin)

theorem ce_normalizedRestrictionTo_observation {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (origin : J)
    (hshock : U.shock U.root = T.shock origin) :
    observation M U (normalizedRestrictionTo M T U z origin hshock) U.root =
      observation M T z origin := by
  have hκ : 0 < ∑ h, (nodeQ M T z (T.parent origin) h)⁻¹ :=
    Finset.sum_pos (fun h _ => inv_pos.mpr (Regularity.ce_nodeQ_pos_from_primitives M T hz h _))
      Finset.univ_nonempty
  unfold normalizedRestrictionTo
  rw [pullback_observation, (eventTreeIso M U (descendantTree M T origin) hshock).root]
  exact restricted_observation M T hz.1 origin hκ _

end CanonicalRestriction

end MarkovEquilibrium.TreeIsomorphism
