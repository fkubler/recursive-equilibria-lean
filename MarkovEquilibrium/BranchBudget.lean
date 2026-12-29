import Mathlib

/-!
# The root budgets of Section 6.5

The one-step and three-step estimates include endogenous binding decisions.
The main theorem proves the large-κ result for a branch correspondence with
a single-valued local Lipschitz selection, uniform wealth bounds, and
separation on that neighbourhood. No existence of a budget solution is used.
BranchBounds, BranchNeighborhood and BranchTheorem discharge these
hypotheses for the actual three-date branch markets.
-/

noncomputable section
namespace MarkovEquilibrium.Branch

open scoped NNReal BigOperators

/-- The sharp upper bound in Lemma 6. -/
theorem flow_bound (c e : ℝ) (hc : 0 < c) (he : 0 < e) :
    (c-e)/c^3 ≤ 4/(27*e^2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 0 ≤ (2*c-3*e)^2*(c+3*e) := by positivity
  linarith only [h]

/-- One link in the lumped KKT chain. The incoming weight is u, outgoing v,
current wealth w and downstream wealth w'. -/
structure Link (u v p α c e w w' : ℝ) : Prop where
  incoming : 0 < u
  flow : 0 < c
  floor_pos : 0 < e
  taste : 0 < α
  stationarity : p = α*v/c^3
  accounting : w = p*(c-e)+w'
  complementarity : v = u ∨ w = 0

def gain (α e : ℝ) := α * (4/(27*e^2))

theorem gain_nonneg {α e : ℝ} (ha : 0 < α) (he : 0 < e) : 0 ≤ gain α e := by
  unfold gain
  positivity

theorem link_bound {u v p α c e w w' Γ : ℝ} (h : Link u v p α c e w w')
    (hn : 0 ≤ Γ) (hw : w' ≤ v * Γ) : w ≤ u * (gain α e + Γ) := by
  rcases h.complementarity with hv|hz
  · rw [h.accounting, h.stationarity, hv]
    rw [hv] at hw
    have f := mul_le_mul_of_nonneg_left (flow_bound c e h.flow h.floor_pos)
      (mul_nonneg h.taste.le h.incoming.le)
    unfold gain
    linear_combination f + hw
  · rw [hz]
    exact mul_nonneg h.incoming.le (add_nonneg (gain_nonneg h.taste h.floor_pos) hn)

/-- Lemma 6(i) on b,n,t with t the whole absorbing annuity. -/
theorem branch_bound {u v w z pb pn pt ab an at' cb cn ct eb en et wb wn wt : ℝ}
    (hb : Link u v pb ab cb eb wb wn)
    (hn : Link v w pn an cn en wn wt)
    (ht : Link w z pt at' ct et wt 0) :
    wb ≤ u * (gain ab eb + (gain an en + gain at' et)) := by
  apply link_bound hb
  · exact add_nonneg (gain_nonneg hn.taste hn.floor_pos)
      (gain_nonneg ht.taste ht.floor_pos)
  apply link_bound hn (gain_nonneg ht.taste ht.floor_pos)
  simpa using link_bound ht (Γ := 0) le_rfl (by simp)

abbrev V := Fin 3 → ℝ

/-- The share-splitting identity (41) bounds the net post-root trade of any
household. It suffices that G lies between 0 and a common upper bound. -/
theorem share_bound (G : V) (B : ℝ) (hG : ∀ i, 0 ≤ G i ∧ G i ≤ B) (i : Fin 3) :
    |G i - (∑ j, G j)/3| ≤ 2*B/3 := by
  have g0 := hG 0
  have g1 := hG 1
  have g2 := hG 2
  fin_cases i <;> rw [abs_le] <;> simp [Fin.sum_univ_succ] <;> constructor <;> linarith

def simplex (x : V) : Prop := (∑ i, x i) = 3 ∧ ∀ i, 0 < x i

def box (δ : ℝ) : Set V :=
  {x | (∑ i, x i) = 3} ∩ Metric.closedBall (1 : V) δ

theorem box_closed (δ : ℝ) : IsClosed (box δ) :=
  (isClosed_eq (by fun_prop) continuous_const).inter Metric.isClosed_closedBall

theorem box_center {δ : ℝ} (hd : 0 ≤ δ) : (1 : V) ∈ box δ :=
  ⟨by simp [Fin.sum_univ_succ]; norm_num, Metric.mem_closedBall_self hd⟩

theorem box_simplex {δ : ℝ} (hd : δ < 1) {x : V} (hx : x ∈ box δ) : simplex x := by
  refine ⟨hx.1, fun i => ?_⟩
  have h := (dist_le_pi_dist x (1 : V) i).trans (Metric.mem_closedBall.mp hx.2)
  rw [Real.dist_eq, Pi.one_apply, abs_le] at h
  linarith

/-- Equation (41) with the upper bound supplied by Lemma 6(i) and (42).
G is total post-root wealth, a is the vector of λ* times Γ. -/
def BranchWealth (x Y a : V) : Prop :=
  ∃ G : V, (∀ i, 0 ≤ G i ∧ G i ≤ a i*(x i)^3) ∧
    ∀ i, Y i = G i - (∑ j, G j)/3

theorem post_bound {x Y a : V} (hx : simplex x) (hw : BranchWealth x Y a) :
    (∑ i, Y i) = 0 ∧ ‖Y‖ ≤ 18*‖a‖ := by
  obtain ⟨G,g,w⟩ := hw
  constructor
  · simp only [w, Fin.sum_univ_succ]
    ring
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    have cap (j : Fin 3) : 0 ≤ G j ∧ G j ≤ 27*‖a‖ := by
      have hj : x j ≤ 3 := by
        rw [← hx.1]
        exact Finset.single_le_sum (f := x) (fun k _ => (hx.2 k).le) (Finset.mem_univ j)
      have hc : (x j)^3 ≤ 27 := by
        calc
          _ ≤ (3:ℝ)^3 := pow_le_pow_left₀ (hx.2 j).le hj _
          _ = 27 := by norm_num
      have ha := le_trans (le_abs_self (a j))
        (show |a j| ≤ ‖a‖ from (Real.norm_eq_abs _ ▸ norm_le_pi_norm a j))
      refine ⟨(g j).1, (g j).2.trans ?_⟩
      rw [mul_comm (27:ℝ)]
      exact mul_le_mul ha hc (pow_nonneg (hx.2 j).le _) (norm_nonneg _)
    rw [Real.norm_eq_abs, w]
    linarith only [share_bound G (27*‖a‖) cap i]

/-- The normalized budget update (44). -/
def update (κ : ℝ) (s Y : V) : V := 1 + κ⁻¹ • (s-Y)

def Budget (κ : ℝ) (s x Y : V) : Prop := ∀ i, κ*(x i-1) - s i + Y i = 0

theorem budget_iff {κ : ℝ} (hk : 0 < κ) (s x Y : V) :
    Budget κ s x Y ↔ update κ s Y = x := by
  rw [funext_iff]
  unfold Budget update
  simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  apply forall_congr'
  intro i
  rw [← div_eq_inv_mul]
  field_simp [hk.ne']
  constructor <;> intro h <;> linarith

theorem pinning {x Y a s : V} {κ : ℝ} (hk : 0 < κ)
    (hx : simplex x) (hw : BranchWealth x Y a) :
    dist (update κ s Y) 1 ≤ (‖s‖ + 18*‖a‖)/κ := by
  rw [update, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hk, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le s Y).trans (add_le_add le_rfl (post_bound hx hw).2)) (inv_pos.mpr hk).le

theorem budget_zero_sum {κ : ℝ} {s Y : V}
    (hs : ∑ i, s i = 0) (hy : ∑ i, Y i = 0) : ∑ i, update κ s Y i = 3 := by
  simp only [update, Pi.add_apply, Pi.one_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hs, hy]
  simp [Fin.sum_univ_succ]

/-- Normalized reduced system. A branch element z records both branch solutions. -/
def Solves {Z : Type*} (B : V → Z → Prop) (Y : Z → V)
    (κ : ℝ) (s : V) (xz : V × Z) : Prop :=
  simplex xz.1 ∧ B xz.1 xz.2 ∧ Budget κ s xz.1 (Y xz.2)

/-- The budget part of Theorem 4(a). Only local regularity of the two
branch solutions is needed. Outside the local box B may be multivalued. -/
theorem large_scale_unique {Z : Type*} (B : V → Z → Prop) (Y : Z → V)
    (a s : V) (hs : (∑ i, s i) = 0)
    (bounds : ∀ x z, simplex x → B x z → BranchWealth x (Y z) a)
    (δ L : ℝ) (hd : 0 < δ) (hd' : δ < 1) (hL : 0 ≤ L)
    (σ : V → Z) (localGraph : ∀ x ∈ box δ, ∀ z, B x z ↔ z = σ x)
    (lip : ∀ x ∈ box δ, ∀ y ∈ box δ, dist (Y (σ x)) (Y (σ y)) ≤ L * dist x y) :
    ∃ κ₀ : ℝ, ∀ κ ≥ κ₀,
      (∃! xz, Solves B Y κ s xz) ∧ (∀ xz, Solves B Y κ s xz → xz.1 ∈ box δ) := by
  refine ⟨max (L+1) ((‖s‖ + 18*‖a‖)/δ), ?_⟩
  intro κ hk
  have kL := (le_max_left _ _).trans hk
  have kδ := (le_max_right _ _).trans hk
  have kp : 0 < κ := by linarith
  have rad : (‖s‖ + 18*‖a‖)/κ ≤ δ :=
    (div_le_iff₀ kp).mpr (by rw [mul_comm δ κ]; exact (div_le_iff₀ hd).mp kδ)
  have inside : ∀ xz, Solves B Y κ s xz → xz.1 ∈ box δ := by
    rintro ⟨x,z⟩ ⟨hx,hz,hu⟩
    refine ⟨hx.1, Metric.mem_closedBall.mpr ?_⟩
    have h := (pinning (s := s) kp hx (bounds _ _ hx hz)).trans rad
    rw [(budget_iff kp _ _ _).mp hu] at h
    exact h
  refine ⟨?_,inside⟩
  let T := fun x => update κ s (Y (σ x))
  have maps : Set.MapsTo T (box δ) (box δ) := by
    intro x hx
    have sx := box_simplex hd' hx
    have b := bounds _ _ sx ((localGraph _ hx _).mpr rfl)
    exact ⟨budget_zero_sum hs (post_bound sx b).1,
      Metric.mem_closedBall.mpr ((pinning kp sx b).trans rad)⟩
  let F : box δ → box δ := maps.restrict T (box δ) (box δ)
  let K : ℝ≥0 := ⟨κ⁻¹*L, mul_nonneg (inv_pos.mpr kp).le hL⟩
  have hF : ContractingWith K F := by
    constructor
    · change κ⁻¹*L < (1 : ℝ)
      rw [inv_mul_lt_iff₀ kp]
      linarith
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (T x) (T y) ≤ κ⁻¹ * L * dist (x : V) (y : V)
      simp only [T, update, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos kp]
      rw [← dist_eq_norm, dist_comm, ← dist_eq_norm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (lip x x.2 y y.2) (inv_pos.mpr kp).le
  letI : Nonempty (box δ) := ⟨⟨1,box_center hd.le⟩⟩
  letI : CompleteSpace (box δ) := (box_closed δ).isComplete.completeSpace_coe
  let x := hF.fixedPoint F
  refine ⟨(x,σ x), ⟨box_simplex hd' x.2, (localGraph x x.2 _).mpr rfl,
      (budget_iff kp _ _ _).mpr (congrArg Subtype.val hF.fixedPoint_isFixedPt)⟩, ?_⟩
  rintro ⟨y,z⟩ hy
  have by' := inside _ hy
  have ez : z = σ y := (localGraph y by' z).mp hy.2.1
  have he : T y = y := by
    have h : Budget κ s y (Y z) := hy.2.2
    rw [ez] at h
    exact (budget_iff kp _ _ _).mp h
  have fix : Function.IsFixedPt F ⟨y,by'⟩ := Subtype.ext he
  have ey : y = x.val := congrArg Subtype.val (hF.fixedPoint_unique fix)
  exact Prod.ext ey (ez.trans (congrArg σ ey))

/-- Part (b), the calibrated root solves all three ordinary budgets exactly. -/
theorem calibrated_root {Z : Type*} (B : V → Z → Prop) (Y : Z → V)
    (κ : ℝ) {z : Z} (h : B 1 z) : Solves B Y κ (Y z) (1,z) := by
  refine ⟨box_simplex (δ := 0) (by norm_num) (box_center le_rfl), h, ?_⟩
  intro i
  simp

end MarkovEquilibrium.Branch

