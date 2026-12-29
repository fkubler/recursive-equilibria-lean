import MarkovEquilibrium.FiniteOptimality
import MarkovEquilibrium.StationaryTail
import MarkovEquilibrium.DemandExistence

/-! Corollary 2. A finite prefix with absorbing leaves. The layout contains
only the combinatorics of the two trees and their shocks. Its economic
consequences (including summability, prices, and optimality) are derived. -/
noncomputable section
namespace MarkovEquilibrium.Lumping
open Model Continuation StationaryTail FinitePrimitives
attribute [local instance] Classical.propDecidable
variable {H S J N : Type*} [Fintype H] [Fintype S] [Fintype N] [Countable J]
variable {M : Economy H S} {T : EventTree M J}

/-- The fiber over each internal vertex consists of just the vertex itself.
Over a leaf the fiber is its absorbing path, numbered from zero. -/
structure Layout (T : EventTree M J) (N : Type*) where
  tree : RootedTree N
  leaf : N → Prop
  v : N → ℕ → J
  slot : J → N
  age : J → ℕ
  cover : ∀ j, v (slot j) (age j) = j
  start : ∀ i, slot (v i 0) = i
  start_age : ∀ i, age (v i 0) = 0
  single : ∀ j, ¬leaf (slot j) → age j = 0
  slot_tail : ∀ i, leaf i → ∀ k, slot (v i k) = i
  age_tail : ∀ i, leaf i → ∀ k, age (v i k) = k
  root : v tree.root 0 = T.root
  parent : ∀ i, T.parent (v i 0) = v (tree.parent i) 0
  ancestry : ∀ i j, T.toRootedTree.Ancestor (v i 0) j ↔ tree.Ancestor i (slot j)
  tail_only : ∀ i, leaf i → ∀ j k, T.toRootedTree.Ancestor (v i k) j ↔
    slot j = i ∧ k ≤ age j
  shock : ∀ i, leaf i → ∀ k, T.shock (v i k) = T.shock (v i 0)
  absorbing : ∀ i, leaf i → M.transition (T.shock (v i 0)) (T.shock (v i 0)) = 1
  child : ∀ i, leaf i → ∀ k, T.children (v i k) = {v i (k+1)}

namespace Layout
variable (L : Layout T N)
def rate (i : N) := if L.leaf i then 1 - M.beta else 1
def share (j : J) := M.beta ^ L.age j * L.rate (L.slot j)
theorem rate_pos (i : N) : 0 < L.rate i :=
  by unfold rate; split; exact sub_pos.mpr M.beta_lt_one; exact one_pos
theorem share_pos (j : J) : 0 < L.share j :=
  mul_pos (pow_pos M.beta_pos _) (L.rate_pos _)
@[simp] theorem share_start (i : N) : L.share (L.v i 0) = L.rate i := by
  simp [share,L.start,L.start_age]
theorem root_iff (i : N) : L.v i 0 = T.root ↔ i = L.tree.root := by
  rw [← L.root]
  exact ⟨fun h => by simpa only [L.start] using congrArg L.slot h, by rintro rfl; rfl⟩

theorem cases_event (P : J → Prop) (head : ∀ i, P (L.v i 0))
    (tail : ∀ i, L.leaf i → ∀ k, P (L.v i (k+1))) (j : J) : P j := by
  conv => arg 1; rw [← L.cover j]
  cases h : L.age j with
  | zero => exact head _
  | succ n => exact tail _ (by by_contra h'; have := L.single j h'; omega) _

theorem shock_at (j : J) : T.shock j = T.shock (L.v (L.slot j) 0) := by
  induction j using L.cases_event with
  | head i => rw [L.start]
  | tail i h k => rw [L.slot_tail i h, L.shock i h]

theorem uw_tail (i : N) (hl : L.leaf i) (h : H) (k : ℕ) :
    utilityWeight M T h (L.v i k) = M.beta^k * utilityWeight M T h (L.v i 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : utilityWeight M T h (L.v i (k+1)) = M.beta * utilityWeight M T h (L.v i k) := by
      unfold utilityWeight
      rw [(child_info (L.child i hl k)).2.2.2,L.shock i hl (k+1),L.shock i hl k,mul_assoc]
    rw [ha,ih,pow_succ]; ring

/-- An arbitrary signed payment vector becomes an absolutely summable
stream of exactly the same present value. -/
theorem payment (b : N → ℝ) :
    HasSum (fun j => L.share j * b (L.slot j)) (∑ i, b i) := by
  classical
  let f := fun (i : N) (j : J) => if L.slot j = i then L.share j * b i else 0
  have he (i : N) : HasSum (f i) (b i) := by
    by_cases h : L.leaf i
    · have hi : Function.Injective (L.v i) := by
        intro a c ha
        simpa only [L.age_tail i h] using congrArg L.age ha
      apply (hi.hasSum_iff ?_).mp
      · simpa only [Function.comp_def,f,L.slot_tail i h,if_true,share,L.age_tail i h,rate,
          if_pos h,mul_assoc] using
          Absorbing.geometric_budget_hasSum M.beta_pos.le M.beta_lt_one (b i)
      · intro j hj
        exact if_neg (fun hh => hj ⟨L.age j,by rw [← hh,L.cover]⟩)
    · have hm : HasSum (f i) (f i (L.v i 0)) := by
        apply hasSum_single
        intro j hj
        apply if_neg
        intro he
        have hzero := L.single j (by rw [he]; exact h)
        exact hj ((L.cover j).symm.trans (by rw [he,hzero]))
      simpa [f,L.start,L.share_start,rate,h] using hm
  simpa [f] using hasSum_sum (s := Finset.univ) (fun i _ => he i)

variable [Nonempty H] (μ : H → ℝ) (hμ : ∀ h, 0 < μ h)
def market : FiniteEconomy H N where
  households_nonempty := inferInstance
  tree := L.tree
  gamma := M.gamma
  gamma_pos := M.gamma_pos
  a h i := utilityWeight M T h (L.v i 0) / L.rate i
  a_pos h i := div_pos (utilityWeight_pos M T h _) (L.rate_pos i)
  floor h i := M.floor h (T.shock (L.v i 0))
  floor_nonneg h i := (M.floor_pos h _).le
  resources i := M.resources (T.shock (L.v i 0))
  slack_pos i := by
    rw [ContinuationAccounting.resources_sub_floor_sum]
    exact M.pledgeable_sum_pos _
  mu := μ
  mu_pos := hμ

def compress (z : AllocationPrices H J) : AllocationPrices H N :=
  ⟨fun i => z.price (L.v i 0) / L.rate i,fun h i => z.consumption h (L.v i 0)⟩
def expand (b : AllocationPrices H N) : AllocationPrices H J :=
  ⟨fun j => L.share j * b.price (L.slot j), fun h j => b.consumption h (L.slot j)⟩

theorem compress_expand (b : AllocationPrices H N) : L.compress (L.expand b) = b := by
  cases b
  simp [compress,expand,L.start,mul_div_cancel_left₀ _ (L.rate_pos _).ne']

theorem expand_compress {z : AllocationPrices H J} (hz : InnerConfiguration M T μ z) :
    L.expand (L.compress z) = z := by
  have st (i : N) (h : L.leaf i) := lemma5 hz (L.v i) (L.absorbing i h)
    (fun k => by rw [L.child i h]; simp)
  have p : (L.expand (L.compress z)).price = z.price := by
    funext j
    induction j using L.cases_event with
    | head i => simp [expand,compress,L.start,mul_div_cancel₀ _ (L.rate_pos _).ne']
    | tail i h k =>
      simp only [expand,compress,share,L.slot_tail i h,L.age_tail i h]
      rw [mul_assoc,mul_div_cancel₀ _ (L.rate_pos i).ne']
      exact (st i h _).2.1.symm
  have c : (L.expand (L.compress z)).consumption = z.consumption := by
    funext h j
    induction j using L.cases_event with
    | head i => simp [expand,compress,L.start]
    | tail i hl k =>
      simp only [expand,compress,L.slot_tail i hl]
      exact ((st i hl _).2.2.1 h).symm
  cases z
  exact congrArg₂ AllocationPrices.mk p c

variable (b : AllocationPrices H N)
theorem wealth_head (h : H) (i : N) :
    W M T (L.expand b) h (L.v i 0) =
      finiteWealth (L.market μ hμ) h b.price (b.consumption h) i := by
  let d := fun n => if L.tree.Ancestor i n then
      b.price n * (b.consumption h n - M.floor h (T.shock (L.v n 0))) else 0
  change _ = ∑ n, d n
  rw [← (L.payment d).tsum_eq]
  apply tsum_congr
  intro j
  simp only [expand,d,L.ancestry]
  rw [L.shock_at j]
  split <;> simp only [mul_zero,mul_assoc]

theorem wealth_tail (hb : ∀ i, 0 < b.price i) (h : H) {i : N} (hl : L.leaf i) (k : ℕ) :
    W M T (L.expand b) h (L.v i k) =
      M.beta ^ k * (b.price i * (b.consumption h i - M.floor h (T.shock (L.v i 0)))) := by
  have hi : Function.Injective (fun m => L.v i (k + m)) := by
    intro a c ha
    have h' := congrArg L.age ha
    simpa only [L.age_tail i hl,add_right_inj] using h'
  unfold W infiniteWealth
  apply HasSum.tsum_eq
  apply (hi.hasSum_iff ?_).mp
  · have he := (extend_tail M 1 (b.price i) (b.consumption h i)
        (M.floor h (T.shock (L.v i 0))) (hb i) 1 k).1
    convert he using 1
    funext n
    simp only [Function.comp_def,L.tail_only i hl,L.slot_tail i hl,L.age_tail i hl,
      le_add_iff_nonneg_right,Nat.zero_le,and_self,if_true,expand,L.shock i hl,share,
      rate,if_pos hl,mul_assoc]
  · intro j hj
    apply if_neg
    intro ha
    obtain ⟨he,hk⟩ := (L.tail_only i hl j k).mp ha
    exact hj ⟨L.age j-k,by dsimp only; rw [Nat.add_sub_of_le hk,← he,L.cover]⟩

theorem wealth_scale (hb : ∀ i, 0 < b.price i) (h : H) {i : N} (hl : L.leaf i) (k : ℕ) :
    W M T (L.expand b) h (L.v i k) =
      M.beta ^ k * finiteWealth (L.market μ hμ) h b.price (b.consumption h) i := by
  rw [← L.wealth_head μ hμ, L.wealth_tail b hb h hl k,L.wealth_tail b hb h hl 0,pow_zero,one_mul]

theorem q_head (h : H) (i : N) :
    nodeQ M T (L.expand b) (L.v i 0) h =
    (L.market μ hμ).a h i * Real.rpow (b.consumption h i) (-M.gamma h) / b.price i := by
  simp only [nodeQ,expand,L.start,L.share_start,market]
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

theorem q_tail (h : H) {i : N} (hl : L.leaf i) (k : ℕ) :
    nodeQ M T (L.expand b) (L.v i k) h = nodeQ M T (L.expand b) (L.v i 0) h := by
  unfold nodeQ
  rw [L.uw_tail i hl h k]
  simp only [expand,share,L.start,L.start_age,
    L.slot_tail i hl,L.age_tail i hl,pow_zero,one_mul,mul_assoc]
  rw [mul_div_mul_left _ _ (pow_pos M.beta_pos _).ne']

theorem incoming_head (h : H) (i : N) :
    incomingQ M T μ (L.expand b) h (L.v i 0) =
    if i = L.tree.root then μ h else nodeQ M T (L.expand b) (L.v (L.tree.parent i) 0) h := by
  simp only [incomingQ,L.root_iff,L.parent]

theorem finite_of_inner (hz : InnerConfiguration M T μ (L.expand b)) :
    IsFiniteClearing (L.market μ hμ) b.price b.consumption := by
  let q := fun h i => nodeQ M T (L.expand b) (L.v i 0) h
  let ν := fun h => treeIncrement L.tree (μ h) (q h)
  have he (h : H) (i : N) : effectiveQ (L.market μ hμ) ν h i = q h i := by
    change μ h - ancestorSum L.tree (treeIncrement L.tree (μ h) (q h)) i = q h i
    rw [ancestorSum_treeIncrement,sub_sub_cancel]
  have hn (h : H) (i : N) :
      ν h i = incomingQ M T μ (L.expand b) h (L.v i 0) - q h i := by
    rw [L.incoming_head]
    simp only [ν,treeIncrement,q,ite_sub]
  have hp (i : N) : 0 < b.price i := by
    have h := hz.price_pos (L.v i 0)
    simp only [expand,L.start,L.share_start] at h
    exact (mul_pos_iff_of_pos_left (L.rate_pos i)).mp h
  have hc (h : H) (i : N) : 0 < b.consumption h i := by
    simpa only [expand,L.start] using hz.consumption_pos h (L.v i 0)
  have hk : FiniteKKT (L.market μ hμ) b.price b.consumption ν := by
    refine ⟨hp,hc,fun h => ⟨fun i => (hc h i).le,fun i => ?_⟩,
      fun h i => ?_,fun h i => ?_,fun h i => ?_,fun h i => ?_⟩
    · rw [← L.wealth_head μ hμ]
      exact hz.wealth_nonneg _ _
    · rw [hn]
      exact sub_nonneg.mpr (hz.multiplier_drop _ _)
    · rw [he]
      exact PrimitiveBounds.inner_nodeQ_pos hz _ _
    · rw [he]
      unfold q
      rw [L.q_head μ hμ, mul_div_cancel₀ _ (hp i).ne']
      rfl
    · rw [hn,← L.wealth_head μ hμ]
      exact hz.complementarity _ _
  refine ⟨hp,finiteKKT_isAuxiliaryDemand _ _ _ _ hk,fun i => ?_⟩
  simpa only [expand,L.start,market] using hz.clearing (L.v i 0)

theorem inner_of_finite (hf : IsFiniteClearing (L.market μ hμ) b.price b.consumption) :
    InnerConfiguration M T μ (L.expand b) := by
  let A := L.market μ hμ
  obtain ⟨ν,hk⟩ := auxiliary_profile_has_KKT A (finiteKKT_exists A) ⟨b.price,hf.1⟩ _ hf.2.1
  have hq (h : H) (i : N) :
      nodeQ M T (L.expand b) (L.v i 0) h = effectiveQ A ν h i := by
    rw [L.q_head μ hμ]
    exact (div_eq_iff (hf.1 i).ne').mpr ((hk.2.2.2.2.2.1 h i).trans (mul_comm _ _))
  have hν (h : H) (i : N) :
      incomingQ M T μ (L.expand b) h (L.v i 0) - nodeQ M T (L.expand b) (L.v i 0) h = ν h i := by
    rw [L.incoming_head μ b,hq,hq]
    by_cases hi : i = L.tree.root
    · rw [if_pos hi]
      subst i
      change A.mu h - effectiveQ A ν h A.tree.root = _
      rw [effectiveQ_root,sub_sub_cancel]
      rfl
    · rw [if_neg hi,effectiveQ_edge A ν h i hi]
      exact sub_sub_cancel _ _
  have gap (h : H) (i : N) (hl : L.leaf i) (k : ℕ) :
      incomingQ M T μ (L.expand b) h (L.v i (k+1)) =
        nodeQ M T (L.expand b) (L.v i (k+1)) h := by
    obtain ⟨hr,hp,_⟩ := child_info (L.child i hl k)
    rw [incomingQ,if_neg hr,hp,L.q_tail b h hl k,L.q_tail b h hl (k+1)]
  refine ⟨hμ,fun j => mul_pos (L.share_pos j) (hf.1 _),fun h j => hk.2.1 h (L.slot j),
    fun j => ?_,?_,fun h j => ?_,fun h j => ?_,fun h j => ?_⟩
  · rw [L.shock_at j]
    exact hf.2.2 (L.slot j)
  · apply (L.payment (fun i => b.price i * M.resources (T.shock (L.v i 0)))).summable.congr
    intro j
    simp only [expand,mul_assoc]
    rw [← L.shock_at j]
  · induction j using L.cases_event with
    | head i =>
      change 0 ≤ W M T (L.expand b) h (L.v i 0)
      rw [L.wealth_head μ hμ]
      exact (hk.2.2.1 h).2 i
    | tail i hl k =>
      change 0 ≤ W M T (L.expand b) h (L.v i (k+1))
      rw [L.wealth_scale μ hμ b hf.1 h hl]
      exact mul_nonneg (pow_pos M.beta_pos _).le ((hk.2.2.1 h).2 i)
  · induction j using L.cases_event with
    | head i =>
      apply sub_nonneg.mp
      rw [hν]
      exact hk.2.2.2.1 h i
    | tail i hl k => exact (gap h i hl k).ge
  · induction j using L.cases_event with
    | head i =>
      rw [hν]
      exact (congrArg (fun w => ν h i * w) (L.wealth_head μ hμ b h i)).trans (hk.2.2.2.2.2.2 h i)
    | tail i hl k => rw [gap h i hl k,sub_self,zero_mul]

/-- Corollary 2. The forward direction divides the price and the utility
weight at a leaf by 1-β. The inverse expands its payment into an annuity.
The two directions use actual finite utility maximization. -/
def corollary2 :
    {z : AllocationPrices H J // InnerConfiguration M T μ z} ≃
    {b : AllocationPrices H N // IsFiniteClearing (L.market μ hμ) b.price b.consumption} where
  toFun z := ⟨L.compress z.val,L.finite_of_inner μ hμ _ (by
    rw [L.expand_compress μ z.property]; exact z.property)⟩
  invFun b := ⟨L.expand b.val,L.inner_of_finite μ hμ _ b.property⟩
  left_inv z := Subtype.ext (L.expand_compress μ z.property)
  right_inv b := Subtype.ext (L.compress_expand b.val)

end Layout
end MarkovEquilibrium.Lumping
