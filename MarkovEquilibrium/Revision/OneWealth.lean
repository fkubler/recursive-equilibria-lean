import MarkovEquilibrium.Revision.OneAnalytic
import MarkovEquilibrium.Revision.Every
import MarkovEquilibrium.Revision.Impatience

/-! Proposition 1. The wealth process is constant across nodes with
the same shock and current weight, even for a discontinuous policy. -/
noncomputable section
namespace MarkovEquilibrium.Revision.OneDirection
open Model TreeProbability TwoPath Restriction Regularity PrimitiveBounds Impatient
open Classical Filter Set
open scoped Topology
variable {S J : Type*} [Fintype S] [Countable J]
variable {M : Economy Bool S} {T : EventTree M J} {z : AllocationPrices Bool J}

/-- Definition 2 in equality form. Only consumption is required to agree. -/
def Consistent (M : Economy Bool S) (T : EventTree M J) (z : AllocationPrices Bool J) : Prop :=
  ∀ n m, reducedState M T z n = reducedState M T z m →
    ∀ i, z.consumption i n = z.consumption i m

def k (M : Economy Bool S) (T : EventTree M J) (z : AllocationPrices Bool J) (n : J) :=
  (econ M).κ (T.shock n) (z.consumption false n)

variable (hz : CompetitiveEquilibrium M T z)
include hz

lemma sharing (n : J) (i : Bool) :
    z.consumption i n = c M i (T.shock n) (k M T z n) := by
  have he := hz.2.2.1 n
  rw [Fintype.sum_bool] at he
  have h : z.consumption false n ∈ Ioo (0:ℝ) ((econ M).E (T.shock n)) :=
    ⟨ce_consumption_pos M T hz false n,by
      change _ < M.resources _
      linarith [ce_consumption_pos M T hz true n]⟩
  cases i
  · exact ((econ M).c_κ _ h).symm
  · change _ = M.resources _ - (econ M).c₁ _ _
    rw [k,(econ M).c_κ _ h]
    linarith

lemma post_eq (n : J) (s : S) :
    nodeWeights M T z n = post M s (k M T z n) := by
  have eq : nodeQ M T z n =
      fun i => (discountProbability M T n / z.price n) * m M i (T.shock n) (k M T z n) := by
    funext i
    rw [nodeQ,sharing hz n i,m,utilityWeight,Real.rpow_eq_pow]
    ring
  rw [nodeWeights,eq,normalizedInverse_scale _
    (div_pos (discountProbability_pos M T n) (hz.1 n)).ne']
  exact post_independent M (T.shock n) s _

lemma input_eq (n : J) : input (nodeWeights M T z n) = k M T z n := by
  rw [post_eq hz n (T.shock n),input_post]

lemma k_compact : ∃ K : Set ℝ, IsCompact K ∧ ∀ n, k M T z n ∈ K := by
  let a := uniformConsumptionFloor M false
  let b := uniformConsumptionFloor M true
  have ha : 0 < a := uniformConsumptionFloor_pos M _
  have hb : 0 < b := uniformConsumptionFloor_pos M _
  let F (s : S) := (econ M).κ s '' Icc a (M.resources s - b)
  have comp (s : S) : IsCompact (F s) := by
    apply isCompact_Icc.image_of_continuousOn
    apply (shareChart (econ M) s).continuousOn.mono
    intro x hx
    exact ⟨ha.trans_le hx.1,hx.2.trans_lt (sub_lt_self _ hb)⟩
  refine ⟨⋃ s, F s, isCompact_iUnion comp, fun n => mem_iUnion.mpr ⟨T.shock n,
    z.consumption false n, ⟨inner_consumption_uniform_lower (ce_innerConfiguration M T hz) _ _,?_⟩,rfl⟩⟩
  have h := hz.2.2.1 n
  rw [Fintype.sum_bool] at h
  have h' : b ≤ z.consumption true n :=
    inner_consumption_uniform_lower (ce_innerConfiguration M T hz) true n
  linarith only [h,h']

def g (M : Economy Bool S) (i : Bool) := if i then (econ M).g₂ else (econ M).g₁

lemma flow_eq (n : J) (i : Bool) :
    flow M i (T.shock n) (z.consumption i n) = g M i (T.shock n) (k M T z n) := by
  rw [sharing hz n i,flow,rawFlow,← mul_assoc]
  cases i <;> rfl

lemma future_eq (i : Bool) (n : J) (f : S → ℝ)
    (hf : ∀ m ∈ T.children n, f (T.shock m) = Z M T z i m) :
    future M T z i n = avg M f (T.shock n) := by
  unfold future avg
  rw [← TwoPV.sum_by_shock M T n f,div_eq_iff (discountProbability_pos M T n).ne',
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hne,hpar⟩ := (T.child_iff n j).mp hj
  have hd := T.depth_parent j hne
  rw [hpar] at hd
  rw [hf j hj,discountProbability,discountProbability,← hd,pow_succ,T.child_probability n j hj]
  ring

def after (M : Economy Bool S) (T : EventTree M J) (z : AllocationPrices Bool J)
    (i : Bool) (w : Bool → ℝ) (t : S) : ℝ :=
  if h : ∃ n, reducedState M T z n = (t,w) then Z M T z i h.choose else 0

omit hz in
lemma select_child (n : J) (i : Bool) :
    ∃ f : S → ℝ, ∀ j ∈ T.children n, f (T.shock j) = Z M T z i j := by
  let f (s : S) := if h : ∃ j, j ∈ T.children n ∧ T.shock j = s then Z M T z i h.choose else 0
  refine ⟨f,fun j hj => ?_⟩
  have h : ∃ u, u ∈ T.children n ∧ T.shock u = T.shock j := ⟨j,hj,rfl⟩
  have e : h.choose = j := shock_injective_on_children M T n h.choose_spec.1 hj h.choose_spec.2
  simp only [f,dif_pos h,e]

variable (hm : Consistent M T z)
include hm

lemma post_congr {n m : J} (he : reducedState M T z n = reducedState M T z m) :
    nodeWeights M T z n = nodeWeights M T z m := by
  have hs : T.shock n = T.shock m := congrArg Prod.fst he
  rw [post_eq hz n (T.shock n),post_eq hz m (T.shock n)]
  simp only [k,hs,hm n m he false]

lemma wealth_eq (i : Bool) {n m : J} (hs : T.shock n = T.shock m)
    (hw : nodeWeights M T z n = nodeWeights M T z m) : Z M T z i n = Z M T z i m := by
  have hi := ce_innerConfiguration M T hz
  let L := surplusCap M i / (1-M.beta)
  have step (r : ℕ) (u v : J) (h : T.shock u = T.shock v)
      (e : nodeWeights M T z u = nodeWeights M T z v) :
      Z M T z i u - Z M T z i v ≤ M.beta^r * L := by
    induction r generalizing u v with
    | zero =>
      rw [pow_zero,one_mul]
      exact (sub_le_self _ (Z_nonneg hi i v)).trans (Z_bound hi i u)
    | succ r ih =>
      obtain ⟨f,hf⟩ := select_child (M := M) (T := T) (z := z) u i
      obtain ⟨a,ha⟩ := select_child (M := M) (T := T) (z := z) v i
      have ek : k M T z u = k M T z v := by rw [← input_eq hz,← input_eq hz,e]
      rw [Z_split hi,Z_split hi,flow_eq hz,flow_eq hz,ek,
        future_eq hz i u f hf,future_eq hz i v a ha,h,add_sub_add_left_eq_sub,pow_succ',
        mul_assoc,avg,avg,← mul_sub,← Finset.sum_sub_distrib]
      apply mul_le_mul_of_nonneg_left _ M.beta_pos.le
      calc
        _ ≤ ∑ t, M.transition (T.shock v) t * (M.beta ^ r * L) := by
          apply Finset.sum_le_sum
          intro t _
          rcases (M.transition_nonneg (T.shock v) t).eq_or_lt with ht | ht
          · simp [← ht]
          obtain ⟨j,⟨hj,sj⟩,_⟩ := T.successor u t (by rw [h]; exact ht)
          obtain ⟨l,⟨hl,sl⟩,_⟩ := T.successor v t ht
          have ee : reducedState M T z j = reducedState M T z l := by
            rw [reducedState,reducedState,sj,sl,((T.child_iff _ _).mp hj).2,
              ((T.child_iff _ _).mp hl).2,e]
          rw [← mul_sub]
          apply mul_le_mul_of_nonneg_left _ ht.le
          rw [← sj,hf j hj,sj,← sl,ha l hl]
          exact ih j l (sj.trans sl.symm) (post_congr hz hm ee)
        _ = _ := by rw [← Finset.sum_mul,M.transition_sum,one_mul]
  have hlim : Tendsto (fun r : ℕ => M.beta^r * L) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one M.beta_pos.le M.beta_lt_one).mul_const L
  exact le_antisymm (sub_nonpos.mp (ge_of_tendsto' hlim fun r => step r n m hs hw))
    (sub_nonpos.mp (ge_of_tendsto' hlim fun r => step r m n hs.symm hw.symm))

lemma after_at (i : Bool) (n : J) :
    after M T z i (nodeWeights M T z (T.parent n)) (T.shock n) = Z M T z i n := by
  have h : ∃ j, reducedState M T z j = (T.shock n,nodeWeights M T z (T.parent n)) := ⟨n,rfl⟩
  rw [after,dif_pos h]
  have he : reducedState M T z h.choose = reducedState M T z n := h.choose_spec
  exact wealth_eq hz hm i (congrArg Prod.fst he) (post_congr hz hm he)

lemma recursion (i : Bool) (n : J) :
    Z M T z i n = g M i (T.shock n) (k M T z n) +
      avg M (after M T z i (nodeWeights M T z n)) (T.shock n) := by
  rw [Z_split (ce_innerConfiguration M T hz),flow_eq hz]
  congr 1
  apply future_eq hz
  intro m h
  simpa only [((T.child_iff _ _).mp h).2] using after_at hz hm i m
end MarkovEquilibrium.Revision.OneDirection
