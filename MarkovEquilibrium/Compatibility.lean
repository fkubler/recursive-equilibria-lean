import MarkovEquilibrium.Tree

/-!
# Competitive-equilibrium restriction: primitive perturbations

The budget and perturbation lemmas here concern `Model.CompetitiveEquilibrium`
itself. They do not assume an `EconomicBridge` or multiplier compatibility.
-/

noncomputable section
open scoped BigOperators Topology
open Filter

namespace MarkovEquilibrium.Compatibility
open Model


section Accounting
variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable (M : Economy H S) (T : EventTree M J)

theorem endowment_pos (h : H) (s : S) : 0 < M.endowment h s :=
  add_pos_of_pos_of_nonneg (M.floor_pos h s) (M.pledgeable_nonneg h s)

theorem ce_consumption_le_resources {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) (n : J) :
    z.consumption h n ≤ M.resources (T.shock n) := by
  rw [← hz.2.2.1 n]
  exact Finset.single_le_sum (fun j _ => (hz.2.2.2 j).1.1 n) (Finset.mem_univ h)

theorem ce_floor_summable {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) :
    Summable (fun n => z.price n * M.floor h (T.shock n)) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (hz.1 n).le (M.floor_pos h _).le)
    (fun n => ?_) (hz.2.2.2 h).1.2.2.1
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (M.pledgeable_nonneg h _)) (hz.1 n).le

theorem ce_surplus_summable {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) :
    Summable (fun n => z.price n * (z.consumption h n - M.floor h (T.shock n))) := by
  simpa only [mul_sub] using (hz.2.2.2 h).1.2.1.sub (ce_floor_summable M T hz h)

/-- Market clearing and individual weak budget inequalities force every
household's present-value budget to bind. No differentiability or utility
regularity assumption is used. -/
theorem ce_budget_binding {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) :
    (∑' n, z.price n * z.consumption h n) =
      ∑' n, z.price n * M.endowment h (T.shock n) := by
  let gap : H → ℝ := fun j => (∑' n, z.price n * M.endowment j (T.shock n)) -
    ∑' n, z.price n * z.consumption j n
  have hg : ∀ j, 0 ≤ gap j := fun j => sub_nonneg.mpr (hz.2.2.2 j).1.2.2.2.2.1
  have hsum : ∑ j, gap j = 0 := by
    simp only [gap, Finset.sum_sub_distrib]
    rw [← Summable.tsum_finsetSum (fun j (_ : j ∈ Finset.univ) => (hz.2.2.2 j).1.2.2.1),
      ← Summable.tsum_finsetSum (fun j (_ : j ∈ Finset.univ) => (hz.2.2.2 j).1.2.1)]
    simp only [← Finset.mul_sum, hz.2.2.1, Economy.resources, sub_self]
  have hh : gap h = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hg j)).mp hsum h
    (Finset.mem_univ h)
  exact (sub_eq_zero.mp hh).symm

end Accounting

section RealUtility

/-- Real value of CRRA utility on its positive domain. -/
def realUtility (g x : ℝ) : ℝ :=
  if g = 1 then Real.log x else Real.rpow x (1 - g) / (1 - g)

theorem utility_eq_real {g x : ℝ} (hx : 0 < x) :
    utility g x = (realUtility g x : EReal) := by
  simp only [utility, not_le.mpr hx, ↓reduceIte, realUtility]
  split_ifs <;> rfl

theorem hasDerivAt_realUtility {g x : ℝ} (hx : 0 < x) :
    HasDerivAt (realUtility g) (Real.rpow x (-g)) x := by
  by_cases hg : g = 1
  · subst g
    have he : realUtility 1 = Real.log := by funext y; simp [realUtility]
    rw [he]
    simpa [Real.rpow_neg_one] using Real.hasDerivAt_log hx.ne'
  · have hne : 1 - g ≠ 0 := sub_ne_zero.mpr (Ne.symm hg)
    have hp := (Real.hasDerivAt_rpow_const (p := 1 - g) (Or.inl hx.ne')).div_const (1 - g)
    convert hp using 1
    · funext y
      simp [realUtility, hg]
    · rw [show 1 - g - 1 = -g by ring]
      field_simp

def realToEReal : ℝ →+ EReal where
  toFun x := x
  map_zero' := EReal.coe_zero
  map_add' := EReal.coe_add

theorem realToEReal_continuous : Continuous realToEReal := continuous_coe_real_ereal

theorem coe_tsum {J : Type*} {f : J → ℝ} (hf : Summable f) :
    (∑' n, (f n : EReal)) = ((∑' n, f n : ℝ) : EReal) :=
  (hf.hasSum.map realToEReal realToEReal_continuous).tsum_eq

theorem coe_summable {J : Type*} {f : J → ℝ} (hf : Summable f) :
    Summable (fun n => (f n : EReal)) :=
  (hf.hasSum.map realToEReal realToEReal_continuous).summable

end RealUtility

section DerivativeTests

theorem derivative_nonpos_of_right_max {f : ℝ → ℝ} {d δ : ℝ}
    (hd : HasDerivAt f d 0) (hδ : 0 < δ)
    (hmax : ∀ ε, 0 < ε → ε < δ → f ε ≤ f 0) : d ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_right
  have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ :=
    (eventually_lt_nhds hδ).filter_mono inf_le_left
  filter_upwards [self_mem_nhdsWithin, hlt] with ε hε hεδ
  have hεpos : 0 < ε := hε
  simpa only [zero_add, smul_eq_mul] using
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hεpos.le)
      (sub_nonpos.mpr (hmax ε hεpos hεδ))

theorem hasDerivAt_transferUtility {g cn cr pn pr an ar : ℝ} (hcn : 0 < cn) (hcr : 0 < cr) :
    HasDerivAt
      (fun ε => an * realUtility g (cn + ε / pn) + ar * realUtility g (cr - ε / pr))
      (an * Real.rpow cn (-g) / pn - ar * Real.rpow cr (-g) / pr) 0 := by
  have hdn : HasDerivAt (fun ε : ℝ => cn + ε / pn) (1 / pn) 0 :=
    ((hasDerivAt_id (0 : ℝ)).div_const pn).const_add cn
  have hdr : HasDerivAt (fun ε : ℝ => cr - ε / pr) (-(1 / pr)) 0 := by
    simpa only [zero_sub] using
      (hasDerivAt_const (0 : ℝ) cr).sub ((hasDerivAt_id (0 : ℝ)).div_const pr)
  have hun : HasDerivAt (realUtility g) (Real.rpow cn (-g)) (cn + 0 / pn) := by
    simpa using hasDerivAt_realUtility (g := g) hcn
  have hur : HasDerivAt (realUtility g) (Real.rpow cr (-g)) (cr - 0 / pr) := by
    simpa using hasDerivAt_realUtility (g := g) hcr
  convert ((hun.comp 0 hdn).const_mul an).add ((hur.comp 0 hdr).const_mul ar) using 1
  ring

end DerivativeTests

section EdgeTransfers
variable {J : Type*}
attribute [local instance] Classical.propDecidable

/-- Transfer `ε` units of present-value expenditure from `r` to `n`. -/
def edgeTransfer (p c : J → ℝ) (r n : J) (ε : ℝ) (j : J) : ℝ := by
  classical
  exact c j + (if j = n then ε / p n else 0) - (if j = r then ε / p r else 0)

theorem edgeTransfer_at_child {p c : J → ℝ} {r n : J} (hnr : n ≠ r) (ε : ℝ) :
    edgeTransfer p c r n ε n = c n + ε / p n := by
  simp [edgeTransfer, hnr]

theorem edgeTransfer_at_parent {p c : J → ℝ} {r n : J} (hnr : n ≠ r) (ε : ℝ) :
    edgeTransfer p c r n ε r = c r - ε / p r := by
  simp [edgeTransfer, Ne.symm hnr]

theorem edgeTransfer_off {p c : J → ℝ} {r n j : J} (hjn : j ≠ n) (hjr : j ≠ r)
    (ε : ℝ) : edgeTransfer p c r n ε j = c j := by
  simp [edgeTransfer, hjn, hjr]

theorem edgeTransfer_expenditure {p c : J → ℝ} {r n : J}
    (hp : ∀ j, p j ≠ 0) (ε : ℝ) (j : J) :
    p j * edgeTransfer p c r n ε j = p j * c j +
      (if j = n then ε else 0) - (if j = r then ε else 0) := by
  classical
  simp only [edgeTransfer, mul_sub, mul_add]
  congr 1
  · congr 1
    split_ifs with h <;> simp [h, hp, mul_div_cancel₀]
  · split_ifs with h <;> simp [h, hp, mul_div_cancel₀]

theorem edgeTransfer_expenditure_summable {p c : J → ℝ} {r n : J}
    (hp : ∀ j, p j ≠ 0) (hc : Summable (fun j => p j * c j)) (ε : ℝ) :
    Summable (fun j => p j * edgeTransfer p c r n ε j) := by
  classical
  simp_rw [edgeTransfer_expenditure hp]
  exact (hc.add (hasSum_ite_eq n ε).summable).sub (hasSum_ite_eq r ε).summable

theorem edgeTransfer_total_expenditure {p c : J → ℝ} {r n : J}
    (hp : ∀ j, p j ≠ 0) (hc : Summable (fun j => p j * c j)) (ε : ℝ) :
    (∑' j, p j * edgeTransfer p c r n ε j) = ∑' j, p j * c j := by
  classical
  simp_rw [edgeTransfer_expenditure hp]
  rw [Summable.tsum_sub (hc.add (hasSum_ite_eq n ε).summable) (hasSum_ite_eq r ε).summable,
    Summable.tsum_add hc (hasSum_ite_eq n ε).summable]
  simp

theorem edgeTransfer_surplus {p c e : J → ℝ} {r n : J}
    (hp : ∀ j, p j ≠ 0) (ε : ℝ) (j : J) :
    p j * (edgeTransfer p c r n ε j - e j) = p j * (c j - e j) +
      (if j = n then ε else 0) - (if j = r then ε else 0) := by
  rw [mul_sub, edgeTransfer_expenditure hp]
  ring

theorem edgeTransfer_subtree_integrand (T : RootedTree J)
    {p c e : J → ℝ} {n : J} (hn : n ≠ T.root) (hp : ∀ j, p j ≠ 0)
    (ε : ℝ) (v j : J) :
    (if T.Ancestor v j then p j * (edgeTransfer p c (T.parent n) n ε j - e j) else 0) =
    (if T.Ancestor v j then p j * (c j - e j) else 0) +
      (if j = n then (if T.Ancestor v n then ε else 0) else 0) -
      (if j = T.parent n then (if T.Ancestor v (T.parent n) then ε else 0) else 0) := by
  classical
  rw [edgeTransfer_surplus hp]
  by_cases hjn : j = n
  · subst j
    simp only [Ne.symm (parent_ne_self T hn), if_false, if_true, sub_zero]
    split_ifs <;> simp
  · by_cases hjr : j = T.parent n
    · subst j
      simp only [parent_ne_self T hn, if_false, if_true, add_zero]
      split_ifs <;> simp
    · simp only [hjn, hjr, ↓reduceIte, add_zero, sub_zero]

theorem edgeTransfer_subtree_wealth (T : RootedTree J)
    {p c e : J → ℝ} {n : J} (hn : n ≠ T.root) (hp : ∀ j, p j ≠ 0)
    (hc : Summable (fun j => p j * (c j - e j))) (ε : ℝ) (v : J) :
    (∑' j, if T.Ancestor v j then p j * (edgeTransfer p c (T.parent n) n ε j - e j) else 0) =
    (∑' j, if T.Ancestor v j then p j * (c j - e j) else 0) +
      if v = n then ε else 0 := by
  classical
  have hs : Summable (fun j => if T.Ancestor v j then p j * (c j - e j) else 0) :=
    hc.indicator {j | T.Ancestor v j}
  simp_rw [edgeTransfer_subtree_integrand T hn hp ε v]
  rw [Summable.tsum_sub (hs.add (hasSum_ite_eq n _).summable) (hasSum_ite_eq (T.parent n) _).summable,
    Summable.tsum_add hs (hasSum_ite_eq n _).summable]
  simp only [tsum_ite_eq]
  by_cases hvn : v = n
  · subst v
    simp [ancestor_self T n, not_ancestor_parent T hn]
  · have he : T.Ancestor v n ↔ T.Ancestor v (T.parent n) := by
      rw [ancestor_edge T hn, or_iff_right hvn]
    simp [hvn, he]

theorem edgeTransfer_apply {p c : J → ℝ} {r n : J} (hnr : n ≠ r)
    (f : J → ℝ → ℝ) (ε : ℝ) (j : J) :
    f j (edgeTransfer p c r n ε j) = f j (c j) +
      (if j = n then f n (c n + ε / p n) - f n (c n) else 0) +
      (if j = r then f r (c r - ε / p r) - f r (c r) else 0) := by
  by_cases hjn : j = n
  · subst j
    rw [edgeTransfer_at_child hnr]
    simp [hnr]
  · by_cases hjr : j = r
    · subst j
      rw [edgeTransfer_at_parent hnr]
      simp [Ne.symm hnr]
    · rw [edgeTransfer_off hjn hjr]
      simp [hjn, hjr]

theorem edgeTransfer_apply_summable {p c : J → ℝ} {r n : J} (hnr : n ≠ r)
    (f : J → ℝ → ℝ) (hf : Summable (fun j => f j (c j))) (ε : ℝ) :
    Summable (fun j => f j (edgeTransfer p c r n ε j)) := by
  simp_rw [edgeTransfer_apply hnr]
  exact (hf.add (hasSum_ite_eq n _).summable).add (hasSum_ite_eq r _).summable

theorem edgeTransfer_apply_tsum {p c : J → ℝ} {r n : J} (hnr : n ≠ r)
    (f : J → ℝ → ℝ) (hf : Summable (fun j => f j (c j))) (ε : ℝ) :
    (∑' j, f j (edgeTransfer p c r n ε j)) = (∑' j, f j (c j)) +
      (f n (c n + ε / p n) - f n (c n)) +
      (f r (c r - ε / p r) - f r (c r)) := by
  simp_rw [edgeTransfer_apply hnr]
  rw [Summable.tsum_add (hf.add (hasSum_ite_eq n _).summable) (hasSum_ite_eq r _).summable,
    Summable.tsum_add hf (hasSum_ite_eq n _).summable]
  simp

theorem edgeTransfer_pos {p c : J → ℝ} {r n : J} (hnr : n ≠ r)
    (hp : ∀ j, 0 < p j) (hc : ∀ j, 0 < c j) {ε : ℝ}
    (hl : -(p n * c n) < ε) (hu : ε < p r * c r) :
    ∀ j, 0 < edgeTransfer p c r n ε j := by
  intro j
  by_cases hjn : j = n
  · subst j
    rw [edgeTransfer_at_child hnr]
    have hdiv : -c n < ε / p n := (lt_div_iff₀ (hp n)).mpr (by nlinarith)
    linarith
  · by_cases hjr : j = r
    · subst j
      rw [edgeTransfer_at_parent hnr]
      exact sub_pos.mpr ((div_lt_iff₀ (hp r)).mpr (by nlinarith))
    · rw [edgeTransfer_off hjn hjr]
      exact hc j

end EdgeTransfers

section CompetitiveEdgeTransfers
variable {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
variable (M : Economy H S) (T : EventTree M J)

theorem lifetimeUtility_eq_real (h : H) (c : J → ℝ) (hc : ∀ n, 0 < c n)
    (hs : Summable (fun n => utilityWeight M T h n * realUtility (M.gamma h) (c n))) :
    lifetimeUtility M T h c =
      ((∑' n, utilityWeight M T h n * realUtility (M.gamma h) (c n) : ℝ) : EReal) := by
  unfold lifetimeUtility
  simp_rw [utility_eq_real (hc _), ← EReal.coe_mul]
  exact coe_tsum hs

theorem utility_summable_real (h : H) (c : J → ℝ) (hc : ∀ n, 0 < c n)
    (hs : Summable (fun n => utilityWeight M T h n * realUtility (M.gamma h) (c n))) :
    Summable (fun n => (utilityWeight M T h n : EReal) * utility (M.gamma h) (c n)) := by
  simp_rw [utility_eq_real (hc _), ← EReal.coe_mul]
  exact coe_summable hs

/-- A finite transfer is feasible precisely as required by the primitive
subtree floor inequalities: it changes only the child's wealth by `ε`. -/
theorem ce_edgeTransfer_feasible {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H)
    (hs : Summable (fun j => utilityWeight M T h j *
      realUtility (M.gamma h) (z.consumption h j)))
    {n : J} (hn : n ≠ T.root) (ε : ℝ)
    (hc : ∀ j, 0 < edgeTransfer z.price (z.consumption h) (T.parent n) n ε j)
    (hw : 0 ≤ infiniteWealth M T h z.price (z.consumption h) n + ε) :
    HouseholdFeasible M T h z.price (edgeTransfer z.price (z.consumption h) (T.parent n) n ε) := by
  have hp : ∀ j, z.price j ≠ 0 := fun j => (hz.1 j).ne'
  have hnr : n ≠ T.parent n := Ne.symm (parent_ne_self T.toRootedTree hn)
  have hs' := edgeTransfer_apply_summable (p := z.price) hnr
    (fun j x => utilityWeight M T h j * realUtility (M.gamma h) x) hs ε
  refine ⟨fun j => (hc j).le, edgeTransfer_expenditure_summable hp (hz.2.2.2 h).1.2.1 ε,
    (hz.2.2.2 h).1.2.2.1, utility_summable_real M T h _ hc hs', ?_, ?_⟩
  · rw [edgeTransfer_total_expenditure hp (hz.2.2.2 h).1.2.1 ε]
    exact (hz.2.2.2 h).1.2.2.2.2.1
  · intro v hv
    classical
    unfold infiniteWealth
    rw [edgeTransfer_subtree_wealth T.toRootedTree hn hp (ce_surplus_summable M T hz h) ε v]
    by_cases hvn : v = n
    · simpa only [hvn, if_pos rfl] using hw
    · simp only [hvn, ↓reduceIte, add_zero]
      exact (hz.2.2.2 h).1.2.2.2.2.2 v hv

/-- Optimality in the actual CE gives the finite two-node first-order test.
The two displayed regularity hypotheses are separate analytic obligations;
neither a multiplier system nor CE/inner-problem compatibility is assumed. -/
theorem ce_edgeTransfer_utility_inequality {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) (hc : ∀ j, 0 < z.consumption h j)
    (hs : Summable (fun j => utilityWeight M T h j *
      realUtility (M.gamma h) (z.consumption h j)))
    {n : J} (hn : n ≠ T.root) (ε : ℝ)
    (hc' : ∀ j, 0 < edgeTransfer z.price (z.consumption h) (T.parent n) n ε j)
    (hw : 0 ≤ infiniteWealth M T h z.price (z.consumption h) n + ε) :
    utilityWeight M T h n * realUtility (M.gamma h) (z.consumption h n + ε / z.price n) +
      utilityWeight M T h (T.parent n) * realUtility (M.gamma h)
        (z.consumption h (T.parent n) - ε / z.price (T.parent n)) ≤
    utilityWeight M T h n * realUtility (M.gamma h) (z.consumption h n) +
      utilityWeight M T h (T.parent n) * realUtility (M.gamma h) (z.consumption h (T.parent n)) := by
  have hnr : n ≠ T.parent n := Ne.symm (parent_ne_self T.toRootedTree hn)
  have hs' := edgeTransfer_apply_summable (p := z.price) hnr
    (fun j x => utilityWeight M T h j * realUtility (M.gamma h) x) hs ε
  have hmax := (hz.2.2.2 h).2 _ (ce_edgeTransfer_feasible M T hz h hs hn ε hc' hw)
  rw [lifetimeUtility_eq_real M T h _ hc' hs', lifetimeUtility_eq_real M T h _ hc hs,
    EReal.coe_le_coe_iff] at hmax
  rw [edgeTransfer_apply_tsum hnr
    (fun j x => utilityWeight M T h j * realUtility (M.gamma h) x) hs ε] at hmax
  linarith

/-- The edge Euler inequality is derived from household optimality by a
budget-neutral transfer that relaxes exactly one subtree floor. -/
theorem ce_nodeQ_antitone {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) (hc : ∀ j, 0 < z.consumption h j)
    (hs : Summable (fun j => utilityWeight M T h j *
      realUtility (M.gamma h) (z.consumption h j)))
    {n : J} (hn : n ≠ T.root) :
    nodeQ M T z n h ≤ nodeQ M T z (T.parent n) h := by
  have hnr : n ≠ T.parent n := Ne.symm (parent_ne_self T.toRootedTree hn)
  have hd := hasDerivAt_transferUtility (pn := z.price n) (pr := z.price (T.parent n))
    (an := utilityWeight M T h n) (ar := utilityWeight M T h (T.parent n))
    (g := M.gamma h) (hc n) (hc (T.parent n))
  have hdelta : 0 < z.price (T.parent n) * z.consumption h (T.parent n) :=
    mul_pos (hz.1 _) (hc _)
  have hderiv := derivative_nonpos_of_right_max hd hdelta (fun ε hε hεδ => ?_)
  · exact sub_nonpos.mp hderiv
  · have hc' := edgeTransfer_pos hnr hz.1 hc
      (show -(z.price n * z.consumption h n) < ε by nlinarith [mul_pos (hz.1 n) (hc n)]) hεδ
    have hw := (hz.2.2.2 h).1.2.2.2.2.2 n hn
    have hm := ce_edgeTransfer_utility_inequality M T hz h hc hs hn ε hc' (by linarith)
    simpa using hm

/-- If the child's floor is slack, the reverse transfer is also feasible,
forcing equality of the two marginal utility/price ratios. -/
theorem ce_nodeQ_eq_of_wealth_pos {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) (hc : ∀ j, 0 < z.consumption h j)
    (hs : Summable (fun j => utilityWeight M T h j *
      realUtility (M.gamma h) (z.consumption h j)))
    {n : J} (hn : n ≠ T.root)
    (hw : 0 < infiniteWealth M T h z.price (z.consumption h) n) :
    nodeQ M T z n h = nodeQ M T z (T.parent n) h := by
  have hnr : n ≠ T.parent n := Ne.symm (parent_ne_self T.toRootedTree hn)
  have hd := hasDerivAt_transferUtility (pn := z.price n) (pr := z.price (T.parent n))
    (an := utilityWeight M T h n) (ar := utilityWeight M T h (T.parent n))
    (g := M.gamma h) (hc n) (hc (T.parent n))
  rw [← neg_zero] at hd
  have hdn := hd.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).neg)
  have hδ : 0 < min (z.price n * z.consumption h n)
      (infiniteWealth M T h z.price (z.consumption h) n) :=
    lt_min (mul_pos (hz.1 n) (hc n)) hw
  have hderiv := derivative_nonpos_of_right_max hdn hδ (fun ε hε hεδ => ?_)
  · apply le_antisymm (ce_nodeQ_antitone M T hz h hc hs hn)
    dsimp only [nodeQ] at *
    linarith
  · have hecn := (lt_min_iff.mp hεδ).1
    have hew := (lt_min_iff.mp hεδ).2
    have hc' := edgeTransfer_pos hnr hz.1 hc (ε := -ε)
      (by linarith) (by nlinarith [mul_pos (hz.1 (T.parent n)) (hc (T.parent n))])
    have hm := ce_edgeTransfer_utility_inequality M T hz h hc hs hn (-ε) hc' (by linarith)
    simpa using hm

/-- Primitive CE optimality implies edge complementary slackness. -/
theorem ce_nodeQ_complementary {z : AllocationPrices H J}
    (hz : CompetitiveEquilibrium M T z) (h : H) (hc : ∀ j, 0 < z.consumption h j)
    (hs : Summable (fun j => utilityWeight M T h j *
      realUtility (M.gamma h) (z.consumption h j)))
    {n : J} (hn : n ≠ T.root) :
    (nodeQ M T z (T.parent n) h - nodeQ M T z n h) *
      infiniteWealth M T h z.price (z.consumption h) n = 0 := by
  have hw := (hz.2.2.2 h).1.2.2.2.2.2 n hn
  rcases eq_or_lt_of_le hw with he | hp
  · rw [← he, mul_zero]
  · rw [ce_nodeQ_eq_of_wealth_pos M T hz h hc hs hn hp, sub_self, zero_mul]

end CompetitiveEdgeTransfers

end MarkovEquilibrium.Compatibility
