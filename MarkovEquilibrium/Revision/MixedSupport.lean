import MarkovEquilibrium.Restriction
import MarkovEquilibrium.Revision.MixedPlan
import MarkovEquilibrium.Revision.MixedDynamics

/-! Proposition 2(a). The continuum is witnessed by an injective function
from all real numbers, with pairwise distinct initial normalized weights. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Mixed
open Classical Model PaperCE Shock Node Set
set_option maxHeartbeats 1500000

def weights (x : ℝ) : Bool → ℝ :=
  normalizedInverse (fun i => (if i then (1:ℝ) else x^3)⁻¹)

lemma odds {x : ℝ} (hx : 0 < x) : weights x false / weights x true = x^3 := by
  simp only [weights,normalizedInverse, if_true, if_false, Bool.false_eq_true,
    inv_inv, Fintype.sum_bool]
  field_simp
lemma weights_inj {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : weights x = weights y) : x = y := by
  have he := odds hx
  rw [h, odds hy] at he
  exact le_antisymm (le_of_not_gt fun h => (pow_lt_pow_left₀ h hy.le (by decide : 3 ≠ 0)).ne he)
    (le_of_not_gt fun h => (pow_lt_pow_left₀ h hx.le (by decide : 3 ≠ 0)).ne he.symm)

def IsMarkov (M : Economy Bool Shock) (U : EventTree M Node)
    (z : AllocationPrices Bool Node) : Prop :=
  Equilibrium M U z ∧ ∃ c : Shock × (Bool → ℝ) → Bool → ℝ,
    (∀ s i, 0 < c s i) ∧ ∀ n i, c (reducedState M U z n) i = z.consumption i n

abbrev Markov := IsMarkov E T

namespace Run
variable (r : Run)
lemma weight (v : Node) : nodeWeights E T r.plan v = weights (r.ratio v) := by
  have h : nodeQ E T r.plan v =
      fun i => (r.l v)⁻¹ * (if i then (1:ℝ) else r.ratio v ^ 3)⁻¹ := by
    funext i
    rw [r.q, factor, mul_inv]
  rw [nodeWeights, h, Restriction.normalizedInverse_scale _ (inv_ne_zero (r.lp v).ne')]
  rfl

lemma determines {u v : Node} (hs : state u = state v)
    (he : r.ratio (prev u) = r.ratio (prev v)) : r.ratio u = r.ratio v := by
  cases u <;> cases v <;> simp only [state, reduceCtorEq] at hs <;> try contradiction
  · rename_i n k
    cases n <;> cases k <;> simp only [prev,ratio] at he ⊢
    · rename_i k
      exact (not_le_of_gt (r.yb k).2 (he ▸ (r.xb 0).1)).elim
    · rename_i n
      exact (not_le_of_gt (r.yb n).2 (he.symm ▸ (r.xb 0).1)).elim
    · rename_i n k
      exact G_inj (r.xb _).1 (r.xb _).2 (r.xb _).1 (r.xb _).2
        (y := r.y k) (by rw [← he,r.g,he,r.g])
  · exact r.repeat_y _ _ he
  · rename_i n j k l
    cases j <;> cases l <;> exact he

lemma markov : Markov r.plan := by
  let C' : Shock × (Bool → ℝ) → Bool → ℝ :=
    fun s => if h : ∃ v, reducedState E T r.plan v = s then
      fun i => r.plan.consumption i (Classical.choose h) else fun _ => 1
  refine ⟨r.equilibrium,C',?_,?_⟩
  · intro s i
    dsimp only [C']
    split
    · exact r.cp i _
    exact one_pos
  · intro n i
    have h : ∃ v, reducedState E T r.plan v = reducedState E T r.plan n := ⟨n,rfl⟩
    dsimp only [C']
    rw [dif_pos h]
    let v := Classical.choose h
    have he : reducedState E T r.plan v = reducedState E T r.plan n := Classical.choose_spec h
    have hs : state v = state n := congrArg Prod.fst he
    have hw : nodeWeights E T r.plan (prev v) = nodeWeights E T r.plan (prev n) := congrArg Prod.snd he
    rw [r.weight,r.weight] at hw
    have hx := r.determines hs (weights_inj (r.rp _) (r.rp _) hw)
    change C (state v) (r.ratio v) i = C (state n) (r.ratio n) i
    rw [hs,hx]

end Run

def cycle : Run where
  x := fun _ => 1
  y := fun _ => 19/20
  xb := by intro; norm_num
  yb := by intro; norm_num
  f := fun _ => F_zero
  g := fun _ => G_zero
  repeat_y := by intros; rfl

theorem cycle_count : (Support E T cycle.plan).Finite ∧ (Support E T cycle.plan).ncard = 2 := by
  have he : Support E T cycle.plan = {weights 1, weights (19/20)} := by
    ext w
    constructor
    · rintro ⟨v,rfl⟩
      rw [cycle.weight]
      cases v <;> simp [Run.ratio,cycle]
    · rintro (h|h)
      · exact ⟨visit 0,(cycle.weight _).trans h.symm⟩
      · exact ⟨back 0,(cycle.weight _).trans (show w = weights (19/20) from h).symm⟩
  have hd : weights 1 ≠ weights (19/20) :=
    fun h => (by norm_num : (1:ℝ) ≠ 19/20) (weights_inj one_pos (by norm_num) h)
  rw [he]
  exact ⟨Set.toFinite _, Set.ncard_pair hd⟩

abbrev Start := Ioc (1:ℝ) (101/100)
lemma advance (t : Start) : ∃ s : Start, ∃ y : ℝ, 19/20 < y ∧ y < 1 ∧
    s.val < t.val ∧ F t.val y = 0 ∧ G s.val y = 0 := by
  obtain ⟨y,x,hy,hu,hx,hl,hf,hg⟩ := step t.property.1 t.property.2
  exact ⟨⟨x,hx,hl.le.trans t.property.2⟩, y,hy,hu,hl,hf,hg⟩

def nextX (t : Start) := (advance t).choose
def nextY (t : Start) := (advance t).choose_spec.choose
def X (t : Start) (n : ℕ) : Start := (nextX^[n]) t
def Y (t : Start) (n : ℕ) := nextY (X t n)
lemma iteration (t : Start) (n : ℕ) : 19/20 < Y t n ∧ Y t n < 1 ∧
    (X t (n+1)).val < (X t n).val ∧ F (X t n).val (Y t n) = 0 ∧
    G (X t (n+1)).val (Y t n) = 0 := by
  rw [show X t (n+1) = nextX (X t n) from Function.iterate_succ_apply' nextX n t]
  exact (advance (X t n)).choose_spec.choose_spec

def orbit (t : Start) : Run where
  x n := (X t n).val
  y := Y t
  xb n := ⟨(X t n).property.1.le,(X t n).property.2⟩
  yb n := ⟨(iteration t n).1.le,(iteration t n).2.1⟩
  f n := (iteration t n).2.2.2.1
  g n := (iteration t n).2.2.2.2
  repeat_y _ _ h := congrArg nextY (Subtype.ext h)

theorem infinite_count (t : Start) : (Support E T (orbit t).plan).Infinite := by
  have ha : StrictAnti (orbit t).x := strictAnti_nat_of_succ_lt (fun n => (iteration t n).2.2.1)
  have hi : Function.Injective (fun n => weights ((orbit t).x n)) :=
    fun n k h => ha.injective (weights_inj ((orbit t).xp n) ((orbit t).xp k) h)
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n,rfl⟩
  exact ⟨visit n,(orbit t).weight _⟩

def seed (a : ℝ) : Start :=
  ⟨1 + 1 / (100 * (1 + Real.exp a)), by
    have h := Real.exp_pos a
    refine ⟨lt_add_of_pos_right _ (by positivity), ?_⟩
    change 1 + _ ≤ 101 / 100
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith⟩

lemma seed_inj : Function.Injective seed := by
  intro x y he
  have hh := congrArg Subtype.val he
  simp only [seed, add_right_inj, one_div, inv_inj] at hh
  apply Real.exp_injective
  linarith

lemma root_distinct : Function.Injective (fun t => nodeWeights E T (orbit (seed t)).plan T.root) := by
  intro t t' he
  dsimp only at he
  rw [Run.weight, Run.weight] at he
  exact seed_inj (Subtype.ext (weights_inj (one_pos.trans (seed t).property.1)
    (one_pos.trans (seed t').property.1) he))

/-- Proposition 2(a). Every member of the uncountable family has a
different root weight. The very same economy and initial tree also admit
the two-weight cycle. -/
theorem proposition2a :
    (∃ z, Markov z ∧ (Support E T z).Finite ∧ (Support E T z).ncard = 2) ∧
    ∃ f : ℝ → AllocationPrices Bool Node, Function.Injective f ∧
      ∀ t, Markov (f t) ∧ (Support E T (f t)).Infinite := by
  refine ⟨⟨cycle.plan,cycle.markov,cycle_count⟩,fun t => (orbit (seed t)).plan,?_,
    fun t => ⟨(orbit _).markov,infinite_count _⟩⟩
  intro t t' h
  exact root_distinct (congrArg (fun z => nodeWeights E T z T.root) h)

end MarkovEquilibrium.Revision.Mixed
