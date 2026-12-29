import MarkovEquilibrium.InfiniteUniqueness
import MarkovEquilibrium.Restriction
import MarkovEquilibrium.SignedCE
import MarkovEquilibrium.Absorbing

/-! Section 6.1. Stationarity is deduced from the primitive continuation
equations. A positive, nondecreasing sequence of subtree wealths along
an infinite tail would violate summability. -/
noncomputable section
open Filter
namespace MarkovEquilibrium.StationaryTail
open Model Continuation ContinuationAccounting PrimitiveBounds TreeProbability
variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable {M : Economy H S} {T : EventTree M J} {μ : H → ℝ} {z : AllocationPrices H J}
variable {n m : J} {s : S}

theorem only_child (hd : M.transition (T.shock n) s = 1) :
    ∃ m, T.children n = {m} ∧ T.shock m = s := by
  classical
  obtain ⟨m,⟨hm,hs⟩,_⟩ := T.successor n s (by rw [hd]; exact one_pos)
  have hp := children_probability_sum M T n
  rw [← Finset.sum_erase_add _ _ hm, T.child_probability n m hm, hs, hd, mul_one] at hp
  refine ⟨m,Finset.ext fun i => ?_,hs⟩
  rw [Finset.mem_singleton]
  refine ⟨fun hi => ?_, fun h => h.symm ▸ hm⟩
  by_contra hne
  have h := Finset.single_le_sum (f := T.probability)
    (fun j _ => (T.probability_pos j).le) (Finset.mem_erase.mpr ⟨hne,hi⟩)
  linarith [T.probability_pos i]

theorem child_info (he : T.children n = {m}) :
    m ≠ T.root ∧ T.parent m = n ∧ T.depth m = T.depth n + 1 ∧
      discountProbability M T m = M.beta * discountProbability M T n := by
  obtain ⟨hr,hp⟩ := (T.child_iff n m).mp (by simp [he])
  have hd := T.depth_parent m hr
  rw [hp] at hd
  have hb := children_probability_sum M T n
  rw [he,Finset.sum_singleton] at hb
  refine ⟨hr,hp,hd.symm,?_⟩
  unfold discountProbability
  rw [hb,← hd,pow_succ]
  ring

abbrev W (M : Economy H S) (T : EventTree M J) (z : AllocationPrices H J) (h : H) :=
  infiniteWealth M T h z.price (z.consumption h)

variable (hz : InnerConfiguration M T μ z)
include hz

theorem split (he : T.children n = {m}) (h : H) :
    W M T z h n = z.price n * (z.consumption h n - M.floor h (T.shock n)) + W M T z h m := by
  simpa only [he, Finset.sum_singleton] using wealth_split M T hz h n

theorem child_q (he : T.children n = {m}) (h : H) :
    nodeQ M T z m h ≤ nodeQ M T z n h ∧
    (0 < W M T z h m → nodeQ M T z m h = nodeQ M T z n h) := by
  obtain ⟨hr,hp,_⟩ := child_info he
  have hi : incomingQ M T μ z h m = nodeQ M T z n h := by simp [incomingQ,hr,hp]
  exact ⟨hi ▸ hz.multiplier_drop h m, fun hw =>
    (sub_eq_zero.mp ((mul_eq_zero.mp (hz.complementarity h m)).resolve_right hw.ne')).symm.trans hi⟩

theorem wealth_summable (h : H) : Summable (W M T z h) :=
  Summable.of_nonneg_of_le (hz.wealth_nonneg h) (inner_wealth_price_bound hz h)
    ((InfiniteUniqueness.inner_price_summable hz).mul_right _)

theorem surplus (n : J) : ∃ h, M.floor h (T.shock n) < z.consumption h n := by
  by_contra! h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [hz.clearing] at hs
  have ha : 0 < M.slack (T.shock n) := M.pledgeable_sum_pos _
  linarith [resources_sub_floor_sum M (T.shock n)]

theorem price_lower (he : T.children n = {m}) (hs : T.shock m = T.shock n) :
    M.beta * z.price n ≤ z.price m := by
  letI : Nonempty H := ⟨(surplus hz n).choose⟩
  have ht : (∑ h, z.consumption h m) ≤ ∑ h, z.consumption h n := by
    rw [hz.clearing, hz.clearing, hs]
  obtain ⟨h,_,hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty ht
  have hq := (child_q hz he h).1
  have ha : utilityWeight M T h m = M.beta * utilityWeight M T h n := by
    unfold utilityWeight
    rw [hs, (child_info he).2.2.2, mul_assoc]
  simp only [nodeQ, Real.rpow_eq_pow] at hq
  rw [ha, div_le_div_iff₀ (hz.price_pos m) (hz.price_pos n)] at hq
  have h1 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (hz.consumption_pos h m) hc (neg_nonpos.mpr (M.gamma_pos h).le))
    (mul_pos (mul_pos M.beta_pos (utilityWeight_pos M T h n)) (hz.price_pos n)).le
  apply le_of_mul_le_mul_left _ (mul_pos (utilityWeight_pos M T h n)
    (Real.rpow_pos_of_pos (hz.consumption_pos h n) (-M.gamma h)))
  change _ * (_ ^ _) * _ ≤ _ * (_ ^ _) * _
  linarith only [hq,h1]

theorem slack_consumption (he : T.children n = {m}) (hs : T.shock m = T.shock n)
    (h : H) (hw : 0 < W M T z h m) : z.consumption h m ≤ z.consumption h n := by
  by_contra! hlt
  have hq := (child_q hz he h).2 hw
  have ha : utilityWeight M T h m = M.beta * utilityWeight M T h n := by
    unfold utilityWeight
    rw [hs, (child_info he).2.2.2, mul_assoc]
  simp only [nodeQ, Real.rpow_eq_pow] at hq
  rw [ha, div_eq_div_iff (hz.price_pos m).ne' (hz.price_pos n).ne'] at hq
  have h1 := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_neg (hz.consumption_pos h n) hlt (neg_neg_of_pos (M.gamma_pos h)))
    (mul_pos (mul_pos M.beta_pos (utilityWeight_pos M T h n)) (hz.price_pos n))
  have h2 := mul_le_mul_of_nonneg_left (price_lower hz he hs)
    (mul_pos (utilityWeight_pos M T h n)
       (Real.rpow_pos_of_pos (hz.consumption_pos h n) (-M.gamma h))).le
  linarith only [hq,h1,h2]

omit hz in
private theorem no_persistent {f : J → ℝ} (hs : Summable f) (d : J → ℕ)
    (Bad : J → Prop) (hbad : ∀ i, Bad i → ∃ j, Bad j ∧ d i < d j ∧ f i ≤ f j)
    (i : J) (hi : Bad i) (hp : 0 < f i) : False := by
  classical
  have hu := eventually_cofinite.mp
    (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hp))
  let v := hu.toFinset.filter Bad
  have hm (j : J) : j ∈ v ↔ f i ≤ f j ∧ Bad j := by
    simp [v,Set.Finite.mem_toFinset,not_lt]
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image v d ⟨i,(hm i).mpr ⟨le_rfl,hi⟩⟩
  obtain ⟨hl,hb⟩ := (hm k).mp hk
  obtain ⟨j,hj,hd,hf⟩ := hbad k hb
  exact (not_le_of_gt hd) (hmax j ((hm j).mpr ⟨hl.trans hf,hj⟩))

theorem floor_le (ha : M.transition (T.shock n) (T.shock n) = 1) (h : H) :
    M.floor h (T.shock n) ≤ z.consumption h n := by
  by_contra! hlt
  let Bad := fun i => T.shock i = T.shock n ∧ z.consumption h i < M.floor h (T.shock n)
  have step (i : J) (hi : Bad i) : ∃ j, Bad j ∧ T.depth i < T.depth j ∧
      W M T z h i < W M T z h j := by
    obtain ⟨j,he,hs⟩ := only_child (n := i) (T := T) (s := T.shock n) (by rw [hi.1,ha])
    have hw := split hz he h
    rw [hi.1] at hw
    have hn := mul_neg_of_pos_of_neg (hz.price_pos i) (sub_neg.mpr hi.2)
    have hw' : W M T z h i < W M T z h j := by linarith
    exact ⟨j,⟨hs,(slack_consumption hz he (hs.trans hi.1.symm) h
      ((hz.wealth_nonneg h i).trans_lt hw')).trans_lt hi.2⟩,
      by rw [(child_info he).2.2.1]; omega, hw'⟩
  obtain ⟨m,hm,_,hw⟩ := step n ⟨rfl,hlt⟩
  apply no_persistent (wealth_summable hz h) T.depth Bad _ m hm
    ((hz.wealth_nonneg h n).trans_lt hw)
  intro i hi
  obtain ⟨j,b,d,w⟩ := step i hi
  exact ⟨j,b,d,w.le⟩

theorem stationary (ha : M.transition (T.shock n) (T.shock n) = 1)
    (he : T.children n = {m}) (hs : T.shock m = T.shock n) :
    z.price m = M.beta * z.price n ∧
    (∀ h, z.consumption h m = z.consumption h n) ∧
    nodeQ M T z m = nodeQ M T z n := by
  have le (h : H) : z.consumption h m ≤ z.consumption h n := by
    rcases (hz.wealth_nonneg h m).eq_or_lt with hw | hw
    · obtain ⟨j,hj,_⟩ := only_child (n := m) (T := T) (s := T.shock n) (by rw [hs,ha])
      have h1 := split hz hj h
      change 0 = W M T z h m at hw
      rw [← hw,hs] at h1
      apply le_trans _ (floor_le hz ha h)
      apply sub_nonpos.mp
      apply nonpos_of_mul_nonpos_right _ (hz.price_pos m)
      have h2 : 0 ≤ W M T z h j := hz.wealth_nonneg h j
      linarith only [h1,h2]
    · exact slack_consumption hz he hs h hw
  have eq (h : H) : z.consumption h m = z.consumption h n :=
    (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun i _ => le i).mp
      (by rw [hz.clearing,hz.clearing,hs]) h (Finset.mem_univ _)
  obtain ⟨i,hi⟩ := surplus hz m
  obtain ⟨j,hj,_⟩ := only_child (n := m) (T := T) (s := T.shock n) (by rw [hs,ha])
  have hw : 0 < W M T z i m := by
    rw [split hz hj]
    exact add_pos_of_pos_of_nonneg (mul_pos (hz.price_pos m) (sub_pos.mpr hi))
      (hz.wealth_nonneg i j)
  have ha' (h : H) : utilityWeight M T h m = M.beta * utilityWeight M T h n := by
    unfold utilityWeight
    rw [hs,(child_info he).2.2.2,mul_assoc]
  have hp : z.price m = M.beta * z.price n := by
    have hq := (child_q hz he i).2 hw
    simp only [nodeQ,Real.rpow_eq_pow,ha',eq] at hq
    rw [div_eq_div_iff (hz.price_pos m).ne' (hz.price_pos n).ne'] at hq
    apply mul_left_cancel₀ (mul_pos (utilityWeight_pos M T i n)
      (Real.rpow_pos_of_pos (hz.consumption_pos i n) (-M.gamma i))).ne'
    linarith only [hq]
  refine ⟨hp,eq,funext fun h => ?_⟩
  simp only [nodeQ,ha',eq,hp,mul_assoc]
  exact mul_div_mul_left _ _ M.beta_pos.ne'

theorem lumped_wealth (ha : M.transition (T.shock n) (T.shock n) = 1) (h : H) :
    W M T z h n = z.price n / (1-M.beta) * (z.consumption h n - M.floor h (T.shock n)) := by
  let r := (z.consumption h n - M.floor h (T.shock n)) / (1-M.beta)
  let D := fun i => W M T z h i - z.price i * r
  have hD : Summable D :=
    (wealth_summable hz h).sub ((InfiniteUniqueness.inner_price_summable hz).mul_right r)
  let Bad := fun i => T.shock i = T.shock n ∧ z.consumption h i = z.consumption h n
  have step (i : J) (hi : Bad i) : ∃ j, Bad j ∧ T.depth i < T.depth j ∧ D i = D j := by
    obtain ⟨j,he,hs⟩ := only_child (n := i) (T := T) (s := T.shock n) (by rw [hi.1,ha])
    obtain ⟨hp,hc,_⟩ := stationary hz (by rw [hi.1,ha]) he (hs.trans hi.1.symm)
    refine ⟨j,⟨hs,(hc h).trans hi.2⟩, by rw [(child_info he).2.2.1]; omega, ?_⟩
    unfold D r
    rw [split hz he h,hp,hi.1,hi.2]
    field_simp [(sub_pos.mpr M.beta_lt_one).ne']
    <;> ring
  have hz' : D n = 0 := by
    by_contra hn
    apply no_persistent hD.abs T.depth Bad _ n ⟨rfl,rfl⟩ (abs_pos.mpr hn)
    intro i hi
    obtain ⟨j,hb,hd,he⟩ := step i hi
    exact ⟨j,hb,hd,le_of_eq (congrArg abs he)⟩
  rw [sub_eq_zero.mp hz']
  unfold r
  ring

/-- Lemma 5, along any path in the absorbing subtree. -/
theorem lemma5 (v : ℕ → J)
    (h0 : M.transition (T.shock (v 0)) (T.shock (v 0)) = 1)
    (hv : ∀ k, v (k+1) ∈ T.children (v k)) (k : ℕ) :
    T.shock (v k) = T.shock (v 0) ∧
    z.price (v k) = M.beta ^ k * z.price (v 0) ∧
    (∀ h, z.consumption h (v k) = z.consumption h (v 0)) ∧
    nodeQ M T z (v k) = nodeQ M T z (v 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨j,he,hs⟩ := only_child (n := v k) (T := T) (s := T.shock (v 0))
      (by rw [ih.1,h0])
    have hj : v (k+1) = j := by simpa [he] using hv k
    subst j
    obtain ⟨hp,hc,hq⟩ := stationary hz (by rw [ih.1,h0]) he (hs.trans ih.1.symm)
    exact ⟨hs, by rw [hp,ih.2.1,pow_succ]; ring,
      fun h => (hc h).trans (ih.2.2.1 h), hq.trans ih.2.2.2⟩

theorem lumped_marginal (n : J) (h : H) :
    utilityWeight M T h n / (1-M.beta) * (z.consumption h n) ^ (-M.gamma h) /
      (z.price n / (1-M.beta)) = nodeQ M T z n h := by
  simp only [nodeQ,Real.rpow_eq_pow]
  field_simp [(sub_pos.mpr M.beta_lt_one).ne', (hz.price_pos n).ne']

omit hz in
/-- The reverse annuity construction at a terminal node.
Every continuation budget is the terminal wealth times β^k. -/
theorem extend_tail (M : Economy H S) (a p c e : ℝ) (hp : 0 < p) (g : ℝ) (k : ℕ) :
    (HasSum (fun j : ℕ => M.beta ^ (k+j) * ((1-M.beta)*p) * (c-e))
      (M.beta ^ k * (p * (c-e)))) ∧
    M.beta ^ k * ((1-M.beta)*a) * c^(-g) /
      (M.beta ^ k * ((1-M.beta)*p)) = a*c^(-g)/p ∧
    (0 ≤ M.beta ^ k * (p * (c-e)) ↔ 0 ≤ p * (c-e)) := by
  have hb := pow_pos M.beta_pos k
  refine ⟨?_, ?_, mul_nonneg_iff_of_pos_left hb⟩
  · convert Absorbing.geometric_budget_hasSum M.beta_pos.le M.beta_lt_one
      (M.beta^k * (p * (c-e))) using 1
    ext j
    rw [pow_add]
    ring
  · field_simp [hb.ne',hp.ne',(sub_pos.mpr M.beta_lt_one).ne']
    ring

end MarkovEquilibrium.StationaryTail
