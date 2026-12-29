import MarkovEquilibrium.Paper

/-!
# Lemma 14. Order of continuations

Incoming and endogenous weights are represented by their reciprocals μ and
nodeQ. Weighted wealth Z here includes the common discount-probability mass of
the current node, which is one at the root. A single stopping estimate works
for finite and infinite trees. Only the proof of the price inequality requires
finite truncations.
-/
noncomputable section
namespace MarkovEquilibrium.Revision.RichOrder
open Classical Model TreeProbability Continuation ContinuationAccounting PrimitiveBounds
  FiniteLimit UniformTightness FiniteTruncation Filter Topology
open FiniteLimit.Cut

variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable {M : Economy H S} {T : EventTree M J} {μ ν : H → ℝ} {a b : AllocationPrices H J}

lemma flow_strict (h : H) (s : S) (hg : M.gamma h ≤ 1) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) : flow M h s x < flow M h s y := by
  have hy := hx.trans hxy
  have h1 := Real.rpow_le_rpow hx.le hxy.le (sub_nonneg.mpr hg)
  have h2 := (Real.rpow_lt_rpow_iff_of_neg hy hx (neg_neg_of_pos (M.gamma_pos h))).mpr hxy
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_add hy, Real.rpow_one, Real.rpow_one] at h1
  apply mul_lt_mul_of_pos_left _ (M.taste_pos h s)
  change x ^ (-M.gamma h) * (x - M.floor h s) < y ^ (-M.gamma h) * (y - M.floor h s)
  linarith only [h1, mul_lt_mul_of_pos_right h2 (M.floor_pos h s)]

/-- The facts shared by a clearing truncation and the full solution. -/
structure Plan (M : Economy H S) (T : EventTree M J) (μ : H → ℝ)
    (a : AllocationPrices H J) : Prop where
  p : ∀ n, 0 ≤ a.price n
  c : ∀ h n, 0 < a.consumption h n
  clear : ∀ n, ∑ h, a.consumption h n = M.resources (T.shock n)
  w : ∀ h n, 0 ≤ infiniteWealth M T h a.price (a.consumption h) n
  dropQ : ∀ h n, nodeQ M T a n h ≤ incomingQ M T μ a h n
  comp : ∀ h n, (incomingQ M T μ a h n - nodeQ M T a n h) *
    infiniteWealth M T h a.price (a.consumption h) n = 0
  recV : ∀ h n, 0 < a.price n →
    valAt M T a h n = discountProbability M T n * flow M h (T.shock n) (a.consumption h n) +
      ∑ j ∈ T.children n, valAt M T a h j
  bound : ∀ h n, valAt M T a h n ≤
    discountProbability M T n * (surplusCap M h / (1 - M.beta))

lemma of_cut {K : ℕ} (ha : Cut M T K μ a) : Plan M T μ a := by
  refine ⟨ha.price_nonneg, ha.consumption_pos, ha.clearing, ha.wealth_nonneg,
    ha.multiplier_drop, ha.complementarity, ?_, ha.weighted_bound⟩
  intro h n hn
  exact ha.value_eq h n (le_of_not_gt (fun hnk => hn.ne' (ha.price_zero n hnk)))

lemma of_inner (ha : InnerConfiguration M T μ a) : Plan M T μ a := by
  refine ⟨fun n => (ha.price_pos n).le, ha.consumption_pos, ha.clearing, ha.wealth_nonneg,
    ha.multiplier_drop, ha.complementarity, ?_, inner_weighted_wealth_bound ha⟩
  intro h n _
  have hs := (inner_weighted_wealth ha h T.root).1
  simp only [root_ancestor M T, if_true] at hs
  unfold valAt
  simp_rw [(inner_weighted_wealth ha h _).2]
  exact subtreeFlow_split M T hs n

namespace Plan

lemma q_nonneg (A : Plan M T μ a) (h : H) (n : J) : 0 ≤ nodeQ M T a n h :=
  div_nonneg (mul_nonneg (utilityWeight_pos M T h n).le
    (Real.rpow_pos_of_pos (A.c h n) _).le) (A.p n)

lemma q_pos (A : Plan M T μ a) (h : H) (n : J) (hp : 0 < a.price n) : 0 < nodeQ M T a n h :=
  div_pos (mul_pos (utilityWeight_pos M T h n)
    (Real.rpow_pos_of_pos (A.c h n) _)) hp

lemma v_nonneg (A : Plan M T μ a) (h : H) (n : J) : 0 ≤ valAt M T a h n :=
  mul_nonneg (A.q_nonneg h n) (A.w h n)

omit [Countable J] in
lemma v_zero (A : Plan M T μ a) (h : H) (n : J)
    (hd : nodeQ M T a n h < incomingQ M T μ a h n) : valAt M T a h n = 0 := by
  rw [valAt, (mul_eq_zero.mp (A.comp h n)).resolve_left (sub_pos.mpr hd).ne', mul_zero]

lemma c_lt (A : Plan M T μ a) (B : Plan M T ν b) (h : H) (n : J)
    (ha : 0 < a.price n) (hb : 0 < b.price n)
    (hlt : a.price n * nodeQ M T a n h < b.price n * nodeQ M T b n h) :
    b.consumption h n < a.consumption h n := by
  rw [nodeQ, nodeQ, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne'] at hlt
  exact (Real.rpow_lt_rpow_iff_of_neg (A.c h n) (B.c h n)
    (neg_neg_of_pos (M.gamma_pos h))).mp ((mul_lt_mul_left (utilityWeight_pos M T h n)).mp hlt)

lemma c_le (A : Plan M T μ a) (B : Plan M T ν b) (h : H) (n : J)
    (ha : 0 < a.price n) (hb : 0 < b.price n)
    (hle : a.price n * nodeQ M T a n h ≤ b.price n * nodeQ M T b n h) :
    b.consumption h n ≤ a.consumption h n := by
  by_contra! hlt
  rw [nodeQ, nodeQ, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne'] at hle
  exact (not_lt_of_ge ((mul_le_mul_left (utilityWeight_pos M T h n)).mp hle))
    ((Real.rpow_lt_rpow_iff_of_neg (B.c h n) (A.c h n)
      (neg_neg_of_pos (M.gamma_pos h))).mpr hlt)

end Plan

section Stopping
variable (A : Plan M T μ a) (B : Plan M T ν b) (hg : ∀ h, M.gamma h ≤ 1)
    {r : ℝ} (hr : 0 < r) (hp : ∀ n, r * a.price n ≤ b.price n)
    (hs : ∀ n, 0 < b.price n → 0 < a.price n)

private lemma prod_order (h : H) (n : J) (hq : nodeQ M T a n h ≤ r * nodeQ M T b n h)
    (ha : 0 < a.price n) (hb : 0 < b.price n)
    (hp' : r * a.price n ≤ b.price n) (B' : Plan M T ν b) :
    a.price n * nodeQ M T a n h ≤ b.price n * nodeQ M T b n h ∧
      (a.price n * nodeQ M T a n h = b.price n * nodeQ M T b n h →
        a.price n * r = b.price n ∧ nodeQ M T a n h = r * nodeQ M T b n h) := by
  have h1 := mul_le_mul_of_nonneg_left hq ha.le
  have h2 := mul_le_mul_of_nonneg_right hp' (B'.q_nonneg h n)
  refine ⟨by linarith, ?_⟩
  intro he
  exact ⟨mul_right_cancel₀ (B'.q_pos h n hb).ne' (by linarith),
    mul_left_cancel₀ ha.ne' (by linarith)⟩

include A B hr in
private lemma children_le (h : H) (n : J) (hq : nodeQ M T a n h ≤ r * nodeQ M T b n h)
    (d : ℝ) (hd : 0 ≤ d)
    (ih : ∀ j, nodeQ M T a j h ≤ r * nodeQ M T b j h →
      valAt M T b h j ≤ valAt M T a h j + discountProbability M T j * d) :
    (∑ j ∈ T.children n, valAt M T b h j) ≤
    (∑ j ∈ T.children n, valAt M T a h j) + discountProbability M T n * M.beta * d := by
  have he := generation_discount_sum M T n 1
  rw [generation_succ, generation_zero, Finset.singleton_biUnion, pow_one] at he
  rw [← he, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro j hj
  rcases le_or_gt (nodeQ M T a j h) (r * nodeQ M T b j h) with heq | hlt
  · exact ih j heq
  obtain ⟨hne, hpar⟩ := (T.child_iff n j).mp hj
  have h1 := A.dropQ h j
  rw [incomingQ, if_neg hne, hpar] at h1
  have hb : nodeQ M T b j h < incomingQ M T ν b h j := by
    rw [incomingQ, if_neg hne, hpar]
    exact (mul_lt_mul_left hr).mp (hlt.trans_le (h1.trans hq))
  rw [B.v_zero _ _ hb]
  exact add_nonneg (A.v_nonneg h j) (mul_nonneg (discountProbability_pos M T j).le hd)

include A B hg hr hp hs in
/-- Stopping inequality. Before hitting a strict multiplier drop in the
primed plan, its consumption cannot be larger. A geometric remainder handles
infinite paths that never stop. -/
lemma stopping (h : H) (n : J) (hq : nodeQ M T a n h ≤ r * nodeQ M T b n h) :
    valAt M T b h n ≤ valAt M T a h n := by
  let C := surplusCap M h / (1 - M.beta)
  have hc : 0 < C := div_pos (surplusCap_pos M h) (sub_pos.mpr M.beta_lt_one)
  have hb (k : ℕ) (j : J) (hj : nodeQ M T a j h ≤ r * nodeQ M T b j h) :
      valAt M T b h j ≤ valAt M T a h j + discountProbability M T j * (M.beta ^ k * C) := by
    induction k generalizing j with
    | zero =>
      rw [pow_zero, one_mul]
      exact (B.bound h j).trans (le_add_of_nonneg_left (A.v_nonneg h j))
    | succ k ih =>
      have hd := mul_pos (pow_pos M.beta_pos k) hc
      rcases (B.p j).eq_or_lt with he | hjb
      · rw [valAt, nodeQ, ← he, div_zero, zero_mul]
        exact add_nonneg (A.v_nonneg h j)
          (mul_nonneg (discountProbability_pos M T j).le
            (mul_nonneg (pow_nonneg M.beta_pos.le _) hc.le))
      have hja := hs j hjb
      have hle := A.c_le B h j hja hjb (prod_order h j hj hja hjb (hp j) B).1
      have hf : flow M h (T.shock j) (b.consumption h j) ≤
          flow M h (T.shock j) (a.consumption h j) := by
        rcases hle.eq_or_lt with he | hl
        · rw [he]
        exact (flow_strict h _ (hg h) (B.c h j) hl).le
      have ht := children_le A B hr h j hj _ hd.le ih
      rw [B.recV h j hjb, A.recV h j hja, pow_succ]
      linarith only [mul_le_mul_of_nonneg_left hf (discountProbability_pos M T j).le, ht]
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one M.beta_pos.le M.beta_lt_one).mul_const C)
    |>.const_mul (discountProbability M T n) |>.const_add (valAt M T a h n)
  rw [zero_mul, mul_zero, add_zero] at ht
  exact ge_of_tendsto' ht (fun k => hb k n hq)

include A B hg hr hp hs in
lemma stopping_equal (h : H) (n : J) (hb : 0 < b.price n)
    (hq : nodeQ M T a n h ≤ r * nodeQ M T b n h)
    (he : valAt M T a h n ≤ valAt M T b h n) :
    a.price n * r = b.price n ∧ nodeQ M T a n h = r * nodeQ M T b n h := by
  have ha := hs n hb
  obtain ⟨hle, heq⟩ := prod_order h n hq ha hb (hp n) B
  apply heq
  refine le_antisymm hle (le_of_not_gt ?_)
  intro hlt
  have hf := flow_strict h (T.shock n) (hg h) (B.c h n) (A.c_lt B h n ha hb hlt)
  have hch := children_le A B hr h n hq 0 le_rfl
    (fun j hj => by simpa using stopping A B hg hr hp hs h j hj)
  rw [A.recV h n ha, B.recV h n hb] at he
  linarith only [he, hch, mul_lt_mul_of_pos_left hf (discountProbability_pos M T n)]

end Stopping

/-- A local equality in the price comparison forces equality in every
household's multiplier comparison by market clearing. -/
lemma all_equal (A : Plan M T μ a) (B : Plan M T ν b) (n : J)
    (ha : 0 < a.price n) (hb : 0 < b.price n) (r : ℝ)
    (he : a.price n * r = b.price n)
    (hq : ∀ h, r * nodeQ M T b n h ≤ nodeQ M T a n h) :
    ∀ h, nodeQ M T a n h = r * nodeQ M T b n h := by
  have hle (h : H) : b.price n * nodeQ M T b n h ≤ a.price n * nodeQ M T a n h := by
    rw [← he, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hq h) ha.le
  have hc (h : H) := B.c_le A h n hb ha (hle h)
  have hc' := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun i _ => hc i).mp
    ((A.clear n).trans (B.clear n).symm)
  intro h
  refine le_antisymm (le_of_not_gt ?_) (hq h)
  intro hlt
  have hh : b.price n * nodeQ M T b n h < a.price n * nodeQ M T a n h := by
    rw [← he, mul_assoc]
    exact mul_lt_mul_of_pos_left hlt ha
  exact (B.c_lt A h n hb ha hh).ne (hc' h (Finset.mem_univ h))

/-- Lower bounds propagate from the inherited to the current weights. -/
lemma propagate (A : Plan M T μ a) (B : Plan M T ν b) (hg : ∀ h, M.gamma h ≤ 1)
    {r : ℝ} (hr : 0 < r) (hp : ∀ n, r * a.price n ≤ b.price n)
    (hs : ∀ n, 0 < b.price n → 0 < a.price n) (n : J) (hb : 0 < b.price n)
    (hi : ∀ h, r * incomingQ M T ν b h n ≤ incomingQ M T μ a h n) :
    ∀ h, r * nodeQ M T b n h ≤ nodeQ M T a n h := by
  intro h
  by_contra! hlt
  have hd := hlt.trans_le ((mul_le_mul_of_nonneg_left (B.dropQ h n) hr.le).trans (hi h))
  have hv : valAt M T a h n ≤ valAt M T b h n := by
    rw [A.v_zero h n hd]
    exact B.v_nonneg h n
  exact hlt.ne (stopping_equal A B hg hr hp hs h n hb hlt.le hv).2

theorem cut_price_order {K : ℕ} (ha : Cut M T K μ a) (hb : Cut M T K ν b)
    (hg : ∀ h, M.gamma h ≤ 1) (hi : ∀ h, ν h ≤ μ h) (v : J) : a.price v ≤ b.price v := by
  have hmem := mem_truncationSet_iff M T K
  have hne : (truncationSet M T K).Nonempty :=
    ⟨T.root, (hmem _).mpr (by simp [T.depth_root])⟩
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image _ (fun n => b.price n / a.price n) hne
  have hu' := (hmem u).mp hu
  let r := b.price u / a.price u
  have hr : 0 < r := div_pos (hb.price_pos u hu') (ha.price_pos u hu')
  have hp (n : J) : r * a.price n ≤ b.price n := by
    rcases le_or_gt (T.depth n) K with hn | hn
    · exact (le_div_iff₀ (ha.price_pos n hn)).mp (hmin n ((hmem n).mpr hn))
    rw [ha.price_zero n hn, hb.price_zero n hn, mul_zero]
  suffices 1 ≤ r from (le_mul_of_one_le_left (ha.price_nonneg v) this).trans (hp v)
  by_contra! hlt
  have A := of_cut ha
  have B := of_cut hb
  have hs (j : J) (hj : 0 < b.price j) : 0 < a.price j :=
    ha.price_pos j (le_of_not_gt (fun h => hj.ne' (hb.price_zero j h)))
  have strict (k : ℕ) : ∀ n, T.depth n ≤ k → T.depth n ≤ K →
      ∀ h, r * nodeQ M T b n h < nodeQ M T a n h := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro n hn hnK
      have hpa := ha.price_pos n hnK
      have hpb := hb.price_pos n hnK
      have hin (i : H) : r * incomingQ M T ν b i n < incomingQ M T μ a i n := by
        by_cases he : n = T.root
        · rw [incomingQ, incomingQ, if_pos he, if_pos he]
          exact (mul_lt_of_lt_one_left (hb.mu_pos i) hlt).trans_le (hi i)
        rw [incomingQ, incomingQ, if_neg he, if_neg he]
        have hd := T.depth_parent n he
        exact ih (T.depth (T.parent n)) (by omega) _ le_rfl (by omega) i
      have hqw := propagate A B hg hr hp hs n hpb (fun i => (hin i).le)
      have heq (i : H) (hi' : nodeQ M T a n i = r * nodeQ M T b n i) :
          a.price n * r = b.price n ∧ valAt M T b i n = 0 := by
        have hdrop := hi'.trans_lt ((mul_le_mul_of_nonneg_left (B.dropQ i n) hr.le).trans_lt (hin i))
        have h0 := A.v_zero i n hdrop
        have hv : valAt M T a i n ≤ valAt M T b i n := h0.trans_le (B.v_nonneg i n)
        exact ⟨(stopping_equal A B hg hr hp hs i n hpb hi'.le hv).1,
          le_antisymm ((stopping A B hg hr hp hs i n hi'.le).trans_eq h0) (B.v_nonneg i n)⟩
      intro h
      refine (hqw h).lt_of_ne ?_
      intro he
      have he' := all_equal A B n hpa hpb r (heq h he.symm).1 hqw
      have hpos := (mul_pos (slackFloor_pos M) hpb).trans_le (hb.dividend_lower n)
      rw [← hb.dividend_identity] at hpos
      obtain ⟨i, _, hwi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      exact (mul_ne_zero (B.q_pos i n hpb).ne' hwi) (heq i (he' i)).2
  have hstrict := strict (T.depth u) u le_rfl hu'
  have he := all_equal A B u (ha.price_pos u hu') (hb.price_pos u hu') r
    (mul_div_cancel₀ _ (ha.price_pos u hu').ne') (fun i => (hstrict i).le)
  letI := households_nonempty M T
  let i := Classical.arbitrary H
  exact (hstrict i).ne (he i).symm

/-- The compactness argument for a fixed incoming multiplier along an
arbitrary sequence of horizons tending to infinity. -/
theorem subseq_price [Nonempty H] (ha : InnerConfiguration M T μ a)
    (hg : ∀ h, M.gamma h ≤ 1) (z : ℕ → AllocationPrices H J) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop) (hz : ∀ i, Cut M T (k i) μ (z i)) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ n, Tendsto (fun i => (z (l i)).price n) atTop (𝓝 (a.price n)) := by
  obtain ⟨u, _, hlo⟩ := Finset.exists_min_image Finset.univ μ Finset.univ_nonempty
  obtain ⟨v, _, hhi⟩ := Finset.exists_max_image Finset.univ μ Finset.univ_nonempty
  let xp := {p : J → ℝ | ∀ n, p n ∈ Set.Icc 0 (priceCap M (μ u))}
  let xc := {c : H → J → ℝ | ∀ h n, c h n ∈ Set.Icc 0 (M.resources (T.shock n))}
  have hp : IsCompact xp := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hc : IsCompact xc := isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_Icc))
  let x := fun i => ((z i).price, (z i).consumption)
  have hmem (i : ℕ) : x i ∈ xp ×ˢ xc :=
    ⟨fun n => ⟨(hz i).price_nonneg n, (hz i).cut_price_upper (ha.mu_pos u)
      (fun h => hlo h (Finset.mem_univ h)) n⟩,
      fun h n => ⟨((hz i).consumption_pos h n).le, (hz i).consumption_le_resources h n⟩⟩
  obtain ⟨y, _, l, hl, ht⟩ := (hp.prod hc).tendsto_subseq hmem
  have hp' : ∀ n, Tendsto (fun i => (z (l i)).price n) atTop (𝓝 (y.1 n)) :=
    tendsto_pi_nhds.mp ((continuous_fst.tendsto y).comp ht)
  have hc' : ∀ h n, Tendsto (fun i => (z (l i)).consumption h n) atTop (𝓝 (y.2 h n)) :=
    fun h => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ((continuous_snd.tendsto y).comp ht) h)
  have hy : InnerConfiguration M T μ ⟨y.1, y.2⟩ :=
    cut_limit (u := fun _ => μ) (a := fun i => z (l i)) (k := fun i => k (l i))
      (fun i => hz (l i)) (ha.mu_pos u) (fun _ h => hlo h (Finset.mem_univ h)) hp' hc'
      (ha.mu_pos v) (fun _ h => hhi h (Finset.mem_univ h)) (hk.comp hl.tendsto_atTop)
      (fun _ => tendsto_const_nhds)
  have he := PaperPolicy.unique M T (fun h => (hg h).trans (by norm_num)) ha hy
  rw [he]
  exact ⟨l, hl, hp'⟩

/-- Lemma 14(a), prices. The result allows nonconstant tastes and resources. -/
theorem price_order (ha : InnerConfiguration M T μ a) (hb : InnerConfiguration M T ν b)
    (hg : ∀ h, M.gamma h ≤ 1) (hi : ∀ h, ν h ≤ μ h) (n : J) : a.price n ≤ b.price n := by
  letI := households_nonempty M T
  choose f hf using fun k => fixed_cut_of_brouwer M T k (FinitePrimitives.priceBrouwer _ _) μ ha.mu_pos
  choose g hg' using fun k => fixed_cut_of_brouwer M T k (FinitePrimitives.priceBrouwer _ _) ν hb.mu_pos
  obtain ⟨k, hk, hkp⟩ := subseq_price ha hg f id tendsto_id hf
  obtain ⟨l, tl, hlp⟩ := subseq_price hb hg (fun i => g (k i)) k hk.tendsto_atTop (fun i => hg' (k i))
  exact le_of_tendsto_of_tendsto' ((hkp n).comp tl.tendsto_atTop) (hlp n)
    (fun i => cut_price_order (hf (k (l i))) (hg' (k (l i))) hg hi n)

/-- Lemma 14(a), outgoing absolute weights, in reciprocal form. -/
theorem weight_order (ha : InnerConfiguration M T μ a) (hb : InnerConfiguration M T ν b)
    (hg : ∀ h, M.gamma h ≤ 1) (hi : ∀ h, ν h ≤ μ h) (n : J) :
    ∀ h, nodeQ M T b n h ≤ nodeQ M T a n h := by
  have hp (j : J) : 1 * a.price j ≤ b.price j := by simpa using price_order ha hb hg hi j
  suffices ∀ k : ℕ, ∀ j, T.depth j ≤ k → ∀ h, nodeQ M T b j h ≤ nodeQ M T a j h from
    this (T.depth n) n le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro j hj i
    have hin (h : H) : 1 * incomingQ M T ν b h j ≤ incomingQ M T μ a h j := by
      rw [one_mul]
      by_cases he : j = T.root
      · simpa [incomingQ, he] using hi h
      rw [incomingQ, incomingQ, if_neg he, if_neg he]
      have hd := T.depth_parent j he
      exact ih (T.depth (T.parent j)) (by omega) _ le_rfl h
    simpa only [one_mul] using propagate (of_inner ha) (of_inner hb) hg one_pos hp
      (fun t _ => ha.price_pos t) j (hb.price_pos j) hin i

/-- Lemma 14(b), weak comparison at a household with equal incoming weight. -/
theorem wealth_order (ha : InnerConfiguration M T μ a) (hb : InnerConfiguration M T ν b)
    (hg : ∀ h, M.gamma h ≤ 1) (hi : ∀ h, ν h ≤ μ h) (i : H) (he : ν i = μ i) :
    valAt M T b i T.root ≤ valAt M T a i T.root := by
  rcases le_or_gt (nodeQ M T a T.root i) (nodeQ M T b T.root i) with hh | hh
  · exact stopping (of_inner ha) (of_inner hb) hg one_pos
      (fun j => by simpa using price_order ha hb hg hi j) (fun j _ => ha.price_pos j)
      i T.root (by simpa using hh)
  have hd : nodeQ M T b T.root i < incomingQ M T ν b i T.root := by
    have h := ha.multiplier_drop i T.root
    simp only [incomingQ, if_pos rfl] at h ⊢
    exact hh.trans_le (h.trans_eq he.symm)
  rw [(of_inner hb).v_zero i T.root hd]
  exact (of_inner ha).v_nonneg i T.root

/-- Lemma 14(b), strict comparison when both vectors are admissible. -/
theorem wealth_strict (ha : InnerConfiguration M T μ a) (hb : InnerConfiguration M T ν b)
    (hg : ∀ h, M.gamma h ≤ 1) (hi : ∀ h, ν h ≤ μ h) (i : H) (he : ν i = μ i)
    (hne : ν ≠ μ) (had : nodeQ M T a T.root = μ) (hbd : nodeQ M T b T.root = ν) :
    valAt M T b i T.root < valAt M T a i T.root := by
  by_contra! hle
  have hp (j : J) : 1 * a.price j ≤ b.price j := by simpa using price_order ha hb hg hi j
  have heq := stopping_equal (of_inner ha) (of_inner hb) hg one_pos hp
    (fun j _ => ha.price_pos j) i T.root (hb.price_pos T.root) (by rw [had, hbd, he, one_mul]) hle
  have h := all_equal (of_inner ha) (of_inner hb) T.root (ha.price_pos _) (hb.price_pos _) 1
    heq.1 (fun j => by rw [had, hbd, one_mul]; exact hi j)
  apply hne
  funext j
  simpa only [had, hbd, one_mul] using (h j).symm

end MarkovEquilibrium.Revision.RichOrder
