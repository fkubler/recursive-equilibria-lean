import MarkovEquilibrium.Regularity
import MarkovEquilibrium.Continuation

/-!
# Restriction of competitive equilibrium to concrete inner problems

The continuation tree is constructed from descendants of the chosen node.
Its probabilities are conditional probabilities, and prices are rescaled
explicitly. The multiplier inequalities and complementary products are
deduced from actual household optimization by `Regularity`.
-/

noncomputable section
open scoped BigOperators

namespace MarkovEquilibrium.Restriction
open Model Compatibility Regularity Continuation

variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable (M : Economy H S) (T : EventTree M J)

theorem ce_wealth_nonneg_at_root {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) :
    0 ≤ infiniteWealth M T h z.price (z.consumption h) T.root := by
  unfold infiniteWealth
  simp only [TreeProbability.root_ancestor M T, if_true, mul_sub]
  rw [Summable.tsum_sub (hz.2.2.2 h).1.2.1 (ce_floor_summable M T hz h),
    ce_budget_binding M T hz h]
  apply sub_nonneg.mpr
  apply Summable.tsum_le_tsum _ (ce_floor_summable M T hz h) (hz.2.2.2 h).1.2.2.1
  intro n
  apply mul_le_mul_of_nonneg_left _ (hz.1 n).le
  exact le_add_of_nonneg_right (M.pledgeable_nonneg h _)

theorem ce_wealth_nonneg {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) (n : J) :
    0 ≤ infiniteWealth M T h z.price (z.consumption h) n := by
  by_cases hn : n = T.root
  · simpa [hn] using ce_wealth_nonneg_at_root M T hz h
  · exact (hz.2.2.2 h).1.2.2.2.2.2 n hn

/-- Root incoming multipliers are the endogenous root marginal values.
Every field of the concrete inner KKT relation is derived here. -/
theorem ce_innerConfiguration {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) :
    InnerConfiguration M T (nodeQ M T z T.root) z := by
  refine ⟨fun h => ce_nodeQ_pos_from_primitives M T hz h _, hz.1,
    ce_consumption_pos M T hz, hz.2.2.1, hz.2.1, ce_wealth_nonneg M T hz, ?_, ?_⟩
  · intro h n
    unfold incomingQ
    split_ifs with hn
    · simp [hn]
    · exact ce_nodeQ_antitone_from_primitives M T hz h hn
  · intro h n
    unfold incomingQ
    split_ifs with hn
    · simp [hn]
    · exact ce_nodeQ_complementary_from_primitives M T hz h hn

section DescendantTree

theorem ancestor_trans {v m n : J} (hvm : T.toRootedTree.Ancestor v m)
    (hmn : T.toRootedTree.Ancestor m n) : T.toRootedTree.Ancestor v n := by
  obtain ⟨k, hk, hkm⟩ := hvm
  obtain ⟨l, hl, hln⟩ := hmn
  have hdepth : T.depth m = T.depth n - l := by
    rw [← hln]
    exact TreeProbability.depth_iterate M T l n
  refine ⟨k + l, by omega, ?_⟩
  rw [Function.iterate_add_apply, hln, hkm]

theorem ancestor_eq_of_depth_eq {v n : J} (ha : T.toRootedTree.Ancestor v n)
    (hd : T.depth v = T.depth n) : v = n := by
  obtain ⟨k, hk, he⟩ := ha
  have hdepth : T.depth v = T.depth n - k := by
    rw [← he]
    exact TreeProbability.depth_iterate M T k n
  have hk0 : k = 0 := by omega
  simpa only [hk0, Function.iterate_zero, id_eq] using he.symm

abbrev Descendant (origin : J) := {n : J // T.toRootedTree.Ancestor origin n}

def descendantRoot (origin : J) : Descendant M T origin := ⟨origin, ancestor_self T.toRootedTree origin⟩

theorem descendant_ne_root {origin : J} (n : Descendant M T origin) (hn : n.val ≠ origin) :
    n.val ≠ T.root := by
  intro hnr
  have ho := (ancestor_root_iff T.toRootedTree origin).mp (hnr ▸ n.property)
  exact hn (hnr.trans ho.symm)

theorem descendant_parent {origin : J} (n : Descendant M T origin) (hn : n.val ≠ origin) :
    T.toRootedTree.Ancestor origin (T.parent n.val) := by
  exact (ancestor_edge T.toRootedTree (descendant_ne_root M T n hn)).mp n.property |>.resolve_left (Ne.symm hn)

def descendantParent (origin : J) (n : Descendant M T origin) : Descendant M T origin := by
  classical
  exact if hn : n.val = origin then descendantRoot M T origin
    else ⟨T.parent n.val, descendant_parent M T n hn⟩

theorem descendantParent_val {origin : J} (n : Descendant M T origin) (hn : n.val ≠ origin) :
    (descendantParent M T origin n).val = T.parent n.val := by
  simp [descendantParent, hn]

def descendantRootedTree (origin : J) : Model.RootedTree (Descendant M T origin) where
  root := descendantRoot M T origin
  parent := descendantParent M T origin
  depth n := T.depth n.val - T.depth origin
  parent_root := by simp [descendantParent, descendantRoot]
  depth_root := Nat.sub_self _
  depth_eq_zero := by
    intro n hn
    have hd := ancestor_depth T.toRootedTree n.property
    apply Subtype.ext
    apply (ancestor_eq_of_depth_eq M T n.property ?_).symm
    omega
  depth_parent := by
    intro n hn
    have hn' : n.val ≠ origin := fun he => hn (Subtype.ext he)
    rw [descendantParent_val M T n hn']
    have hd := T.depth_parent n.val (descendant_ne_root M T n hn')
    have ha := ancestor_depth T.toRootedTree (descendant_parent M T n hn')
    omega

theorem descendant_child {origin : J} (n : Descendant M T origin) {m : J}
    (hm : m ∈ T.children n.val) : T.toRootedTree.Ancestor origin m := by
  obtain ⟨hmroot, hmparent⟩ := (T.child_iff n.val m).mp hm
  exact (ancestor_edge T.toRootedTree hmroot).mpr (Or.inr (hmparent ▸ n.property))

def descendantChildren (origin : J) (n : Descendant M T origin) : Finset (Descendant M T origin) := by
  classical
  exact (T.children n.val).attach.map ⟨
    fun m : {m : J // m ∈ T.children n.val} => ⟨m.val, descendant_child M T n m.property⟩,
    by
      intro m k h
      apply Subtype.ext
      exact congrArg (fun x : Descendant M T origin => x.val) h⟩

theorem mem_descendantChildren {origin : J} (n m : Descendant M T origin) :
    m ∈ descendantChildren M T origin n ↔ m.val ∈ T.children n.val := by
  classical
  simp only [descendantChildren, Finset.mem_map]
  constructor
  · rintro ⟨k, _, hk⟩
    have he : k.val = m.val := congrArg Subtype.val hk
    exact he ▸ k.property
  · intro hm
    exact ⟨⟨m.val, hm⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

theorem descendant_child_ne_origin {origin : J} {n m : Descendant M T origin}
    (hm : m.val ∈ T.children n.val) : m.val ≠ origin := by
  intro he
  obtain ⟨hmroot, hp⟩ := (T.child_iff n.val m.val).mp hm
  have hd := T.depth_parent m.val hmroot
  have ha := ancestor_depth T.toRootedTree n.property
  rw [hp, he] at hd
  omega

def descendantTree (origin : J) : EventTree M (Descendant M T origin) where
  toRootedTree := descendantRootedTree M T origin
  shock n := T.shock n.val
  probability n := T.probability n.val / T.probability origin
  probability_pos n := div_pos (T.probability_pos n.val) (T.probability_pos origin)
  probability_root := div_self (T.probability_pos origin).ne'
  children := descendantChildren M T origin
  child_iff := by
    intro n m
    rw [mem_descendantChildren M T n m]
    constructor
    · intro hm
      have hmo := descendant_child_ne_origin M T hm
      refine ⟨fun he => hmo (congrArg Subtype.val he), ?_⟩
      apply Subtype.ext
      change (descendantParent M T origin m).val = n.val
      rw [descendantParent_val M T m hmo]
      exact ((T.child_iff n.val m.val).mp hm).2
    · rintro ⟨hmo, hp⟩
      have hmo' : m.val ≠ origin := fun he => hmo (Subtype.ext he)
      apply (T.child_iff n.val m.val).mpr
      refine ⟨descendant_ne_root M T m hmo', ?_⟩
      have he := congrArg Subtype.val hp
      simpa only [descendantRootedTree, descendantParent_val M T m hmo'] using he
  child_probability := by
    intro n m hm
    have he := T.child_probability n.val m.val ((mem_descendantChildren M T n m).mp hm)
    rw [he]
    ring
  successor := by
    intro n s hs
    obtain ⟨m, ⟨hm, hms⟩, huniq⟩ := T.successor n.val s hs
    let m' : Descendant M T origin := ⟨m, descendant_child M T n hm⟩
    refine ⟨m', ⟨(mem_descendantChildren M T n m').mpr hm, hms⟩, ?_⟩
    intro k hk
    apply Subtype.ext
    exact huniq k.val ⟨(mem_descendantChildren M T n k).mp hk.1, hk.2⟩

theorem descendant_iterate_val (origin : J) (k : ℕ) (n : Descendant M T origin)
    (hk : k ≤ (descendantTree M T origin).depth n) :
    (((descendantTree M T origin).parent^[k]) n).val = (T.parent^[k]) n.val := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have hn : n ≠ (descendantTree M T origin).root := by
      intro he
      rw [he, (descendantTree M T origin).depth_root] at hk
      omega
    have hn' : n.val ≠ origin := fun he => hn (Subtype.ext he)
    have hd := (descendantTree M T origin).depth_parent n hn
    have hpar : ((descendantTree M T origin).parent n).val = T.parent n.val :=
      descendantParent_val M T n hn'
    simp only [Function.iterate_succ_apply]
    rw [ih ((descendantTree M T origin).parent n) (by omega), hpar]

theorem descendant_ancestor_iff {origin : J} (v n : Descendant M T origin) :
    (descendantTree M T origin).toRootedTree.Ancestor v n ↔ T.toRootedTree.Ancestor v.val n.val := by
  constructor
  · rintro ⟨k, hk, he⟩
    have hk' : k ≤ T.depth n.val - T.depth origin := hk
    refine ⟨k, hk'.trans (Nat.sub_le _ _), ?_⟩
    have hval := congrArg Subtype.val he
    rw [descendant_iterate_val M T origin k n hk] at hval
    exact hval
  · rintro ⟨k, hk, he⟩
    have hd : T.depth v.val = T.depth n.val - k := by
      rw [← he]
      exact TreeProbability.depth_iterate M T k n.val
    have ho := ancestor_depth T.toRootedTree v.property
    have hk' : k ≤ (descendantTree M T origin).depth n := by
      change k ≤ T.depth n.val - T.depth origin
      omega
    refine ⟨k, hk', ?_⟩
    apply Subtype.ext
    rw [descendant_iterate_val M T origin k n hk']
    exact he

theorem descendant_discountProbability (origin : J) (n : Descendant M T origin) :
    discountProbability M (descendantTree M T origin) n =
      discountProbability M T n.val / discountProbability M T origin := by
  have ho := ancestor_depth T.toRootedTree n.property
  have hp : M.beta ^ (T.depth n.val - T.depth origin) * M.beta ^ T.depth origin =
      M.beta ^ T.depth n.val := by
    rw [← pow_add, Nat.sub_add_cancel ho]
  change M.beta ^ (T.depth n.val - T.depth origin) * (T.probability n.val / T.probability origin) =
    (M.beta ^ T.depth n.val * T.probability n.val) / (M.beta ^ T.depth origin * T.probability origin)
  field_simp [(pow_pos M.beta_pos (T.depth origin)).ne', (T.probability_pos origin).ne']
  nlinarith [congrArg (fun x : ℝ => x * T.probability n.val * T.probability origin) hp]

end DescendantTree

section ConcreteRestriction

/-- Conditional prices with a freely chosen positive multiplier scale. -/
def restrictedAllocation (origin : J) (κ : ℝ) (z : AllocationPrices H J) :
    AllocationPrices H (Descendant M T origin) where
  price n := z.price n.val / (discountProbability M T origin * κ)
  consumption h n := z.consumption h n.val

theorem restricted_nodeQ {z : AllocationPrices H J} (hp : ∀ n, 0 < z.price n)
    (origin : J) {κ : ℝ} (hκ : 0 < κ) (n : Descendant M T origin) (h : H) :
    nodeQ M (descendantTree M T origin) (restrictedAllocation M T origin κ z) n h =
      κ * nodeQ M T z n.val h := by
  unfold nodeQ utilityWeight
  rw [descendant_discountProbability M T origin n]
  change (discountProbability M T n.val / discountProbability M T origin) * M.taste h (T.shock n.val) *
    Real.rpow (z.consumption h n.val) (-M.gamma h) /
    (z.price n.val / (discountProbability M T origin * κ)) =
    κ * (discountProbability M T n.val * M.taste h (T.shock n.val) * Real.rpow (z.consumption h n.val) (-M.gamma h) / z.price n.val)
  field_simp [(discount_pos M T origin).ne', hκ.ne', (hp n.val).ne']
  <;> ring

theorem restricted_wealth (origin : J) (κ : ℝ) (z : AllocationPrices H J)
    (h : H) (v : Descendant M T origin) :
    infiniteWealth M (descendantTree M T origin) h
      (restrictedAllocation M T origin κ z).price ((restrictedAllocation M T origin κ z).consumption h) v =
      infiniteWealth M T h z.price (z.consumption h) v.val / (discountProbability M T origin * κ) := by
  classical
  unfold infiniteWealth
  simp_rw [descendant_ancestor_iff M T]
  change (∑' n : Descendant M T origin, if T.toRootedTree.Ancestor v.val n.val then
    z.price n.val / (discountProbability M T origin * κ) *
      (z.consumption h n.val - M.floor h (T.shock n.val)) else 0) = _
  let f : J → ℝ := fun n => if T.toRootedTree.Ancestor v.val n then
    z.price n * (z.consumption h n - M.floor h (T.shock n)) else 0
  have he : (fun n : Descendant M T origin => if T.toRootedTree.Ancestor v.val n.val then
    z.price n.val / (discountProbability M T origin * κ) *
      (z.consumption h n.val - M.floor h (T.shock n.val)) else 0) =
      fun n => f n.val / (discountProbability M T origin * κ) := by
    funext n
    dsimp [f]
    split_ifs <;> ring
  rw [he, tsum_div_const]
  have hsupport : Function.support f ⊆ {n | T.toRootedTree.Ancestor origin n} := by
    intro n hn
    have hav : T.toRootedTree.Ancestor v.val n := by
      by_contra hnot
      exact hn (by simp [f, hnot])
    exact ancestor_trans M T v.property hav
  exact congrArg (fun x : ℝ => x / (discountProbability M T origin * κ))
    (tsum_subtype_eq_of_support_subset hsupport)

theorem restricted_incomingQ {z : AllocationPrices H J} (hp : ∀ n, 0 < z.price n)
    (origin : J) {κ : ℝ} (hκ : 0 < κ) (h : H) (n : Descendant M T origin) :
    incomingQ M (descendantTree M T origin)
      (fun h => κ * nodeQ M T z (T.parent origin) h) (restrictedAllocation M T origin κ z) h n =
      κ * nodeQ M T z (T.parent n.val) h := by
  classical
  unfold incomingQ
  split_ifs with hn
  · have hval : n.val = origin := congrArg Subtype.val hn
    rw [hval]
  · rw [restricted_nodeQ M T hp origin hκ]
    have hno : n.val ≠ origin := fun he => hn (Subtype.ext he)
    rw [show ((descendantTree M T origin).parent n).val = T.parent n.val from
      descendantParent_val M T n hno]

/-- Every CE, on every actual subtree, belongs to the concrete infinite
inner KKT relation with the inherited incoming marginal multipliers. -/
theorem ce_subtree_innerConfiguration {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (origin : J) {κ : ℝ} (hκ : 0 < κ) :
    InnerConfiguration M (descendantTree M T origin)
      (fun h => κ * nodeQ M T z (T.parent origin) h) (restrictedAllocation M T origin κ z) := by
  have hden : 0 < discountProbability M T origin * κ := mul_pos (discount_pos M T origin) hκ
  refine ⟨fun h => mul_pos hκ (ce_nodeQ_pos_from_primitives M T hz h _),
    fun n => div_pos (hz.1 n.val) hden,
    fun h n => ce_consumption_pos M T hz h n.val,
    fun n => hz.2.2.1 n.val, ?_, ?_, ?_, ?_⟩
  · have hs : Summable (fun n : Descendant M T origin => z.price n.val * M.resources (T.shock n.val)) :=
      hz.2.1.subtype {n | T.toRootedTree.Ancestor origin n}
    convert hs.mul_right (discountProbability M T origin * κ)⁻¹ using 1
    funext n
    change z.price n.val / (discountProbability M T origin * κ) * M.resources (T.shock n.val) = _
    ring
  · intro h n
    rw [restricted_wealth M T origin κ z h n]
    exact div_nonneg (ce_wealth_nonneg M T hz h n.val) hden.le
  · intro h n
    rw [restricted_nodeQ M T hz.1 origin hκ, restricted_incomingQ M T hz.1 origin hκ]
    apply mul_le_mul_of_nonneg_left _ hκ.le
    by_cases hn : n.val = T.root
    · simp [hn, T.parent_root]
    · exact ce_nodeQ_antitone_from_primitives M T hz h hn
  · intro h n
    rw [restricted_nodeQ M T hz.1 origin hκ, restricted_incomingQ M T hz.1 origin hκ,
      restricted_wealth M T origin κ z h n]
    by_cases hn : n.val = T.root
    · simp [hn, T.parent_root]
    · have he := ce_nodeQ_complementary_from_primitives M T hz h hn
      calc
        (κ * nodeQ M T z (T.parent n.val) h - κ * nodeQ M T z n.val h) *
            (infiniteWealth M T h z.price (z.consumption h) n.val / (discountProbability M T origin * κ)) =
          (κ / (discountProbability M T origin * κ)) *
            ((nodeQ M T z (T.parent n.val) h - nodeQ M T z n.val h) *
              infiniteWealth M T h z.price (z.consumption h) n.val) := by ring
        _ = 0 := by rw [he, mul_zero]

/-- Inverse incoming Negishi weights fix the otherwise arbitrary common
multiplier scale. This is the normalized inner problem used by the policy. -/
theorem ce_subtree_innerConfiguration_normalized [Nonempty H] {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (origin : J) :
    InnerConfiguration M (descendantTree M T origin)
      (fun h => (nodeWeights M T z (T.parent origin) h)⁻¹)
      (restrictedAllocation M T origin (∑ h, (nodeQ M T z (T.parent origin) h)⁻¹) z) := by
  have hκ : 0 < ∑ h, (nodeQ M T z (T.parent origin) h)⁻¹ :=
    Finset.sum_pos (fun h _ => inv_pos.mpr (ce_nodeQ_pos_from_primitives M T hz h _)) Finset.univ_nonempty
  have he : (fun h => (nodeWeights M T z (T.parent origin) h)⁻¹) =
      fun h => (∑ j, (nodeQ M T z (T.parent origin) j)⁻¹) * nodeQ M T z (T.parent origin) h := by
    funext h
    unfold nodeWeights normalizedInverse
    rw [inv_div]
    simp only [div_eq_mul_inv, inv_inv]
  rw [he]
  exact ce_subtree_innerConfiguration M T hz origin hκ

theorem normalizedInverse_scale (q : H → ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    normalizedInverse (fun h => κ * q h) = normalizedInverse q := by
  funext h
  unfold normalizedInverse
  simp only [mul_inv_rev]
  rw [← Finset.sum_mul]
  exact mul_div_mul_right _ _ (inv_ne_zero hκ)

theorem restricted_nodeWeights {z : AllocationPrices H J} (hp : ∀ n, 0 < z.price n)
    (origin : J) {κ : ℝ} (hκ : 0 < κ) (n : Descendant M T origin) :
    nodeWeights M (descendantTree M T origin) (restrictedAllocation M T origin κ z) n =
      nodeWeights M T z n.val := by
  unfold nodeWeights
  have he : nodeQ M (descendantTree M T origin) (restrictedAllocation M T origin κ z) n =
      fun h => κ * nodeQ M T z n.val h := funext (restricted_nodeQ M T hp origin hκ n)
  rw [he]
  exact normalizedInverse_scale _ hκ.ne'

/-- Restriction preserves precisely the consumption/outgoing-weight
observation used in the Markov policy statement. -/
theorem restricted_observation {z : AllocationPrices H J} (hp : ∀ n, 0 < z.price n)
    (origin : J) {κ : ℝ} (hκ : 0 < κ) (n : Descendant M T origin) :
    observation M (descendantTree M T origin) (restrictedAllocation M T origin κ z) n =
      observation M T z n.val := by
  unfold observation
  rw [restricted_nodeWeights M T hp origin hκ n]
  rfl

end ConcreteRestriction

end MarkovEquilibrium.Restriction
