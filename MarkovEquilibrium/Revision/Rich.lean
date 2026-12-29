import MarkovEquilibrium.PolicyUniform
import MarkovEquilibrium.TwoPV

/-!
# Section 7.2 and Appendix C.7 — the high-discount side

The shock type doubles as the household type. We compute the two values of
continuation wealth at constant consumption and discount-probability prices.
The resulting division works on every positive-probability tree at the chosen
initial shock. Neither a candidate equilibrium nor a Bellman solution is an
input of `theorem7b`. This direction allows arbitrary positive risk aversion.
-/
noncomputable section
namespace MarkovEquilibrium.Revision.Rich
open Classical Model TreeProbability Continuation ContinuationAccounting PaperCE

variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]

/-- Convert a nonnegative solution of a finite-state recursion into its actual
subtree present value, using summability to discharge transversality. -/
theorem discounted_value (M : Economy H S) (T : EventTree M J)
    (V g : S → ℝ) (hV : ∀ s, 0 ≤ V s)
    (h : ∀ s, V s = g s + M.beta * ∑ t, M.transition s t * V t) (v : J) :
    subtreeFlow M T (fun n => discountProbability M T n * g (T.shock n)) v =
    discountProbability M T v * V (T.shock v) := by
  let A := fun n => discountProbability M T n * V (T.shock n)
  have hs := discountProbability_summable M T
  refine TwoPV.balance_value M T (A := A)
    (fun n => mul_nonneg (discountProbability_pos M T n).le (hV _))
    (Regularity.summable_discount_shock M T hs V)
    (Regularity.summable_discount_shock M T hs g) ?_ v
  intro n
  have hsum : (∑ j ∈ T.children n, A j) =
      discountProbability M T n * (M.beta * ∑ t, M.transition (T.shock n) t * V t) := by
    rw [← TwoPV.sum_by_shock M T n V]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    obtain ⟨hne, hpar⟩ := (T.child_iff n j).mp hj
    have hd := T.depth_parent j hne
    rw [hpar] at hd
    dsimp only [A, discountProbability]
    rw [← hd, pow_succ, T.child_probability n j hj]
    ring
  rw [hsum, ← mul_add, ← h]

theorem discounted_root (M : Economy H S) (T : EventTree M J)
    (V g : S → ℝ) (hV : ∀ s, 0 ≤ V s)
    (h : ∀ s, V s = g s + M.beta * ∑ t, M.transition s t * V t) :
    (∑' n, discountProbability M T n * g (T.shock n)) = V (T.shock T.root) := by
  have e := discounted_value M T V g hV h T.root
  simp only [subtreeFlow, root_ancestor M T, if_true] at e
  rw [show discountProbability M T T.root = 1 by
    simp [discountProbability, T.depth_root, T.probability_root], one_mul] at e
  exact e

/-- Sufficient conditions for a constant plan, including a primitive budget
test at the initial shock. -/
theorem constant_plan (M : Economy H S) (T : EventTree M J)
    (x : ℝ) (hx : 0 < x) (hxsum : ∀ s, (Fintype.card H : ℝ) * x = M.resources s)
    (ht : ∀ i s t, M.taste i s = M.taste i t)
    (V : H → S → ℝ) (hv : ∀ i s, 0 ≤ V i s)
    (he : ∀ i s, V i s = (x - M.floor i s) + M.beta * ∑ t, M.transition s t * V i t)
    (hf : ∀ i s, M.pledgeable i s = (1 - M.beta) * V i (T.shock T.root)) :
    Equilibrium M T ⟨discountProbability M T, fun _ _ => x⟩ := by
  let z : AllocationPrices H J := ⟨discountProbability M T, fun _ _ => x⟩
  let μ := fun i => M.taste i (T.shock T.root) * x ^ (-M.gamma i)
  have hq (i : H) (n : J) : nodeQ M T z n i = μ i := by
    change (discountProbability M T n * M.taste i (T.shock n)) *
      x ^ (-M.gamma i) / discountProbability M T n = μ i
    dsimp only [μ]
    rw [ht i (T.shock n) (T.shock T.root)]
    field_simp [(discountProbability_pos M T n).ne']
    ring
  have hi (i : H) (n : J) : incomingQ M T μ z i n = μ i := by
    simp [incomingQ, hq]
  have hs := discountProbability_summable M T
  have hz : InnerConfiguration M T μ z := by
    refine ⟨fun i => mul_pos (M.taste_pos i _) (Real.rpow_pos_of_pos hx _),
      discountProbability_pos M T, fun _ _ => hx, ?_,
      Regularity.summable_discount_shock M T hs M.resources, ?_, ?_, ?_⟩
    · intro n
      simpa [z] using hxsum (T.shock n)
    · intro i n
      have e := discounted_value M T (V i) (fun s => x - M.floor i s) (hv i) (he i) n
      exact le_trans (mul_nonneg (discountProbability_pos M T n).le (hv i (T.shock n))) e.ge
    · intro i n
      rw [hi, hq]
    · intro i n
      rw [hi, hq, sub_self, zero_mul]
  apply equilibrium_of_zero_net hz
  intro i
  let g := fun s => x - M.floor i s
  let f := M.pledgeable i
  let v := V i (T.shock T.root)
  have h1 : (∑' n, discountProbability M T n * g (T.shock n)) = v :=
    discounted_root M T (V i) g (hv i) (he i)
  have h2 : (∑' n, discountProbability M T n * f (T.shock n)) = v := by
    apply discounted_root M T (fun _ => v) f (fun _ => hv i _)
    intro s
    rw [← Finset.sum_mul, M.transition_sum, one_mul]
    change v = M.pledgeable i s + M.beta * v
    rw [hf]
    dsimp only [v]
    ring
  have hnet : (fun n => z.price n * (z.consumption i n - M.endowment i (T.shock n))) =
      fun n => discountProbability M T n * g (T.shock n) -
        discountProbability M T n * f (T.shock n) := by
    funext n
    dsimp [z, g, f, Economy.endowment]
    ring
  rw [hnet, (Regularity.summable_discount_shock M T hs g).tsum_sub
    (Regularity.summable_discount_shock M T hs f), h1, h2, sub_self]

/-- Assumptions for the constant-allocation calculation. The tighter lower
bound on aggregate resources and the upper bound on risk aversion in (21)
are only needed for the low-discount argument. -/
structure Data (M : Economy H H) where
  low : ℝ
  high : ℝ
  p : ℝ
  ω : ℝ
  gap : low < high
  p_pos : 0 < p
  scarcity : ω < (Fintype.card H : ℝ) * high
  resource : ∀ s, M.resources s = ω
  floors : ∀ i s, M.floor i s = low + (if i = s then high - low else 0)
  change : ∀ s t, s ≠ t → M.transition s t = p
  tastes : ∀ i s t, M.taste i s = M.taste i t

namespace Data
variable {M : Economy H H} (D : Data M)

def d := D.ω - D.high - ((Fintype.card H : ℝ) - 1) * D.low
def q := (Fintype.card H : ℝ) * D.high - D.ω
def threshold := D.q / (D.q + (Fintype.card H : ℝ) * D.p * D.d)
def denom := 1 - M.beta + M.beta * (Fintype.card H : ℝ) * D.p
def spread := (D.high - D.low) / D.denom
def x := D.ω / (Fintype.card H : ℝ)
def base := (D.x - D.high + M.beta * ((Fintype.card H : ℝ) - 1) * D.p * D.spread) /
  (1 - M.beta)
def value (i s : H) := D.base + D.spread - (if s = i then D.spread else 0)

lemma slack (s : H) : M.slack s = D.d := by
  rw [← resources_sub_floor_sum M s, D.resource]
  simp only [D.floors, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, d]
  ring

lemma diag (s : H) : M.transition s s = 1 - ((Fintype.card H : ℝ) - 1) * D.p := by
  have e (t : H) : M.transition s t = D.p + (if t = s then M.transition s s - D.p else 0) := by
    by_cases ht : t = s
    · subst t
      simp
    · rw [if_neg ht, add_zero, D.change s t (Ne.symm ht)]
  have he : (∑ t, (D.p + (if t = s then M.transition s s - D.p else 0))) = 1 :=
    (Finset.sum_congr rfl (fun t _ => (e t).symm)).trans (M.transition_sum s)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at he
  linarith

lemma expect (i s : H) : (∑ t, M.transition s t * D.value i t) =
    D.base + D.spread - M.transition s i * D.spread := by
  simp only [value, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
    ← Finset.sum_mul, M.transition_sum, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma denom_pos : 0 < D.denom :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr M.beta_lt_one)
    (mul_nonneg (mul_nonneg M.beta_pos.le (Nat.cast_nonneg _)) D.p_pos.le)

lemma spread_eq : D.denom * D.spread = D.high - D.low :=
  mul_div_cancel₀ _ D.denom_pos.ne'

lemma base_eq : (1 - M.beta) * D.base =
    D.x - D.high + M.beta * ((Fintype.card H : ℝ) - 1) * D.p * D.spread :=
  mul_div_cancel₀ _ (sub_pos.mpr M.beta_lt_one).ne'

lemma bellman (i s : H) :
    D.value i s = (D.x - M.floor i s) + M.beta * ∑ t, M.transition s t * D.value i t := by
  rw [D.expect, value, D.floors]
  by_cases h : s = i
  · subst s
    rw [if_pos rfl, if_pos rfl, D.diag]
    linarith only [D.base_eq]
  · rw [if_neg h, if_neg (Ne.symm h), D.change s i h]
    have he := D.spread_eq
    unfold denom at he
    linarith only [D.base_eq, he]

variable [Nonempty H]

lemma card_pos : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos

lemma d_pos : 0 < D.d := by
  let s := Classical.arbitrary H
  rw [← D.slack s]
  exact M.pledgeable_sum_pos s

omit [Nonempty H] in
lemma q_pos : 0 < D.q := sub_pos.mpr D.scarcity

lemma x_eq : (Fintype.card H : ℝ) * D.x = D.ω :=
  mul_div_cancel₀ _ (card_pos (H := H)).ne'

lemma x_pos : 0 < D.x := by
  let s := Classical.arbitrary H
  apply div_pos _ (card_pos (H := H))
  rw [← D.resource s]
  exact Regularity.resources_pos M s s

/-- Equation (119), including the equality case. -/
theorem base_nonneg_iff : 0 ≤ D.base ↔ D.threshold ≤ M.beta := by
  let n : ℝ := Fintype.card H
  have hn : 0 < n := card_pos (H := H)
  have hβ := sub_pos.mpr M.beta_lt_one
  have hd : 0 < D.q + n * D.p * D.d :=
    add_pos D.q_pos (mul_pos (mul_pos hn D.p_pos) D.d_pos)
  have hden := D.denom_pos
  have he : n * (1 - M.beta) * D.denom * D.base =
      M.beta * (D.q + n * D.p * D.d) - D.q := by
    calc
      _ = D.denom * (n * ((1 - M.beta) * D.base)) := by ring
      _ = D.denom * (D.ω - n * D.high) +
          n * M.beta * (n - 1) * D.p * (D.denom * D.spread) := by
        rw [D.base_eq]
        dsimp only [n]
        linear_combination D.denom * D.x_eq
      _ = _ := by
        rw [D.spread_eq]
        dsimp only [d, q, denom, n]
        ring
  conv_rhs => rw [threshold, div_le_iff₀ hd, ← sub_nonneg, ← he]
  exact (mul_nonneg_iff_of_pos_left (mul_pos (mul_pos hn hβ) hden)).symm

lemma nonneg (h : D.threshold ≤ M.beta) (i s : H) : 0 ≤ D.value i s := by
  have hbase := D.base_nonneg_iff.mpr h
  have hs : 0 < D.spread := div_pos (sub_pos.mpr D.gap) D.denom_pos
  unfold value
  split_ifs <;> linarith

lemma total (s : H) : (∑ i, (1 - M.beta) * D.value i s) = D.d := by
  rw [← Finset.mul_sum]
  simp only [value, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have he := D.spread_eq
  unfold denom at he
  unfold d
  linear_combination (Fintype.card H : ℝ) * D.base_eq +
    ((Fintype.card H : ℝ) - 1) * he + D.x_eq

/-- The replacement division leaves all aggregate data unchanged. -/
def division (h : D.threshold ≤ M.beta) (s₀ : H) : Economy H H :=
  { M with
    pledgeable := fun i _ => (1 - M.beta) * D.value i s₀
    pledgeable_nonneg := fun i _ => mul_nonneg (sub_pos.mpr M.beta_lt_one).le (D.nonneg h i s₀)
    pledgeable_sum_pos := fun _ => (D.total s₀).symm ▸ D.d_pos }

lemma same (h : D.threshold ≤ M.beta) (s₀ : H) :
    Paper.SameAggregate M (D.division h s₀) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  funext s
  exact (D.total s₀).trans (D.slack s).symm

/-- Theorem 7(b). The choice of division precedes the choice of tree. -/
theorem theorem7b (h : D.threshold ≤ M.beta) (s₀ : H) :
    ∃ N : Economy H H, Paper.SameAggregate M N ∧
      ∀ {K : Type*} [Countable K] (T : EventTree N K), T.shock T.root = s₀ →
        Equilibrium N T ⟨discountProbability N T, fun _ _ => D.ω / (Fintype.card H : ℝ)⟩ := by
  refine ⟨D.division h s₀, D.same h s₀, ?_⟩
  intro K _ T hr
  refine constant_plan (D.division h s₀) T D.x D.x_pos ?_ D.tastes D.value
    (D.nonneg h) D.bellman ?_
  · intro s
    rw [(D.same h s₀).resources, D.resource]
    exact D.x_eq
  · intro i s
    rw [hr] <;> rfl

end Data
end MarkovEquilibrium.Revision.Rich
