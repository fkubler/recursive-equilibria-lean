import MarkovEquilibrium.TwoOperator
import MarkovEquilibrium.TwoEquilibrium

/-! Section 5. Theorem 2 including its primitive sufficient conditions. -/
noncomputable section
namespace MarkovEquilibrium
open Set Real TwoAcyclic TwoCriterion
variable {S : Type*} [Fintype S]

namespace TwoSharing.Economy
variable (d : Economy S)

lemma flow_bound {θ x γ e Y : ℝ} (hθ : 0 < θ) (hx : 0 < x) (he : 0 < e) (hg : 0 < γ)
    (hy : x ≤ Y) : θ * x^(-γ) * (x-e) ≤ θ * e^(-γ) * Y := by
  have P := Real.rpow_pos_of_pos hx (-γ)
  have Q := Real.rpow_pos_of_pos he (-γ)
  rcases le_total x e with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_pos hθ P).le (sub_nonpos.mpr h)).trans
      (mul_nonneg (mul_pos hθ Q).le (hx.le.trans hy))
  · exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos he h (neg_nonpos.mpr hg.le)) hθ.le)
      (by linarith) (sub_nonneg.mpr h) (mul_pos hθ Q).le

lemma cap_exists : ∃ M, 0 ≤ M ∧ ∀ s k, d.g₁ s k ≤ (1-d.β)*M ∧ d.g₂ s k ≤ (1-d.β)*M := by
  let B₁ := fun s => d.θ₁ s*(d.e₁ s)^(-d.γ₁)*d.E s
  let B₂ := fun s => d.θ₂ s*(d.e₂ s)^(-d.γ₂)*d.E s
  have h₁ : ∀ s, 0 < B₁ s := fun s => mul_pos (mul_pos (d.ht₁ s)
    (Real.rpow_pos_of_pos (d.he₁ s) _)) (d.hE s)
  have h₂ : ∀ s, 0 < B₂ s := fun s => mul_pos (mul_pos (d.ht₂ s)
    (Real.rpow_pos_of_pos (d.he₂ s) _)) (d.hE s)
  have h : ∀ s, 0 ≤ B₁ s+B₂ s := fun s => (add_pos (h₁ s) (h₂ s)).le
  have hn := sub_pos.mpr d.hβ'
  refine ⟨(∑ s, (B₁ s+B₂ s))/(1-d.β),
    div_nonneg (Finset.sum_nonneg (fun s _ => h s)) hn.le, ?_⟩
  intro s k
  rw [mul_div_cancel₀ _ hn.ne']
  have hl : B₁ s+B₂ s ≤ ∑ t, (B₁ t+B₂ t) :=
    Finset.single_le_sum (fun t _ => h t) (Finset.mem_univ _)
  constructor
  · have hu : d.g₁ s k ≤ B₁ s :=
      flow_bound (d.ht₁ s) (d.pos₁ s k) (d.he₁ s) d.hg₁ (d.mem s k).2.le
    exact hu.trans ((le_add_of_nonneg_right (h₂ s).le).trans hl)
  · have hu : d.g₂ s k ≤ B₂ s :=
      flow_bound (d.ht₂ s) (d.pos₂ s k) (d.he₂ s) d.hg₂ (sub_le_self _ (d.pos₁ s k).le)
    exact hu.trans ((le_add_of_nonneg_left (h₁ s).le).trans hl)

omit [Fintype S] in
lemma separate (s : S) (x y : ℝ) (hx : d.g₁ s x ≤ 0) (hy : d.g₂ s y ≤ 0) : x < y := by
  obtain ⟨u,v,huv,hl,hr⟩ := d.data.signs s
  have hu : x ≤ u := le_of_not_gt (fun h => (not_lt.mpr hx) (hl x h))
  have hv : v ≤ y := le_of_not_gt (fun h => (not_lt.mpr hy) (hr y h))
  exact hu.trans_lt (huv.trans_le hv)

theorem selection_local [Nonempty S] (row : ∀ s, ∑ t, d.P s t = 1)
    {l u M₁ M₂ : ℝ} (lu : l < u) (hm : 0 ≤ M₁ ∧ 0 ≤ M₂)
    (hcap : ∀ s k, d.g₁ s k ≤ (1-d.β)*M₁ ∧ d.g₂ s k ≤ (1-d.β)*M₂)
    (low : ∀ s, d.g₁ s l + d.β*M₁ < 0)
    (high : ∀ s, d.g₂ s u + d.β*M₂ < 0)
    {ψ φ : ℝ → ℝ} (hpos : ∀ k, 0 < ψ k ∧ 0 < φ k)
    (hψ : Monotone ψ) (hφ : Antitone φ)
    (hg : ∀ s, StrictMonoOn (fun k => ψ k * d.g₁ s k) (Icc l u) ∧
      StrictAntiOn (fun k => φ k * d.g₂ s k) (Icc l u)) :
    ∃ H : S → Band, ∀ s, d.data.Solves s H := by
  let g := fun h : Bool => if h then d.g₂ else d.g₁
  let w := fun h : Bool => if h then (fun k => -φ k) else ψ
  have hstrong : ∀ h s, StrictMonoOn (fun k => w h k * g h s k) (Icc l u) := by
    intro h s
    cases h
    · exact (hg s).1
    · intro a ha b hb hab
      simp only [w,g,if_true,neg_mul]
      exact neg_lt_neg ((hg s).2 ha hb hab)
  let Q : TwoCompact.Setup S := {
    β := d.β
    P := d.P
    g := g
    w := w
    l := l
    u := u
    M := fun h => if h then M₂ else M₁
    hβ := d.hβ
    lt := d.hβ'
    hp := d.hp
    row := row
    lu := lu
    hm := by rintro (_|_); exact hm.1; exact hm.2
    cap := by rintro (_|_) s k; exact (hcap s k).1; exact (hcap s k).2
    cont := by rintro (_|_) s; exact d.cont_g₁ s; exact d.cont_g₂ s
    low := low
    high := high
    sep := d.separate
    pos := fun k => (hpos k).1
    neg := fun k => neg_neg_of_pos (hpos k).2
    mono := by
      rintro (_|_)
      · exact hψ
      · intro u v h
        exact neg_le_neg (hφ h)
    strict := hstrong }
  exact Q.stationary

theorem selection [Nonempty S] (row : ∀ s, ∑ t, d.P s t = 1)
    (test : Eligible (1/d.γ₁) (1/d.γ₂) d.χ) :
    ∃ H : S → Band, ∀ s, d.data.Solves s H := by
  obtain ⟨ψ,φ,_,_,hpos,hψ,hφ,hg⟩ := d.integrating_factors test
  obtain ⟨M,hm,hcap⟩ := d.cap_exists
  have hβ := mul_nonneg d.hβ.le hm
  have hx : ∀ s, ∃ x, d.g₁ s x < -(d.β*M) := fun s => d.data.short₁ s _
  have hy : ∀ s, ∃ y, d.g₂ s y < -(d.β*M) := fun s => d.data.short₂ s _
  choose x hxl using hx
  choose y hyr using hy
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  have low : ∀ s, d.g₁ s (x i) + d.β*M < 0 := by
    intro s
    have he := hi s (Finset.mem_univ _)
    have hf := (hg s).2.1.monotone he
    have hr : ψ (x i) * d.g₁ s (x i) < ψ (x i) * (-(d.β*M)) := hf.trans_lt
      ((mul_lt_mul_of_pos_left (hxl s) (hpos (x s)).1).trans_le
        (mul_le_mul_of_nonpos_right (hψ he) (neg_nonpos.mpr hβ)))
    linarith only [lt_of_mul_lt_mul_left hr (hpos _).1.le]
  have high : ∀ s, d.g₂ s (y j) + d.β*M < 0 := by
    intro s
    have he := hj s (Finset.mem_univ _)
    have hf := (hg s).2.2.antitone he
    have hr : φ (y j) * d.g₂ s (y j) < φ (y j) * (-(d.β*M)) := hf.trans_lt
      ((mul_lt_mul_of_pos_left (hyr s) (hpos (y s)).2).trans_le
        (mul_le_mul_of_nonpos_right (hφ he) (neg_nonpos.mpr hβ)))
    linarith only [lt_of_mul_lt_mul_left hr (hpos _).2.le]
  exact d.selection_local row (d.separate i _ _ (by linarith [low i]) (by linarith [high i]))
    ⟨hm,hm⟩ hcap low high hpos hψ hφ (fun s =>
      ⟨(hg s).2.1.strictMonoOn _, (hg s).2.2.strictAntiOn _⟩)

end TwoSharing.Economy

namespace TwoPath
open Model Statements
variable {J : Type*} [Countable J] (M : Model.Economy Bool S) (T : EventTree M J)

def Test : Prop := Eligible (1/M.gamma false) (1/M.gamma true) (econ M).χ

/-- A continuous policy and one represented signed-budget equilibrium.
The stronger requirement of representing *every* equilibrium is absent. -/
def MarkovExists [TopologicalSpace S] : Prop :=
  ∃ P, Continuous P ∧ (∀ y, ValidObservation (P y)) ∧
    ∃ z, PaperCE.Equilibrium M T z ∧ Represents M T P z

variable [TopologicalSpace S] [DiscreteTopology S]

/-- Theorem 2. No assumptions on equilibrium, fixed points, optimality or
compatibility. The only additional restriction is the explicit test (25). -/
theorem theorem2 (test : Test M) : MarkovExists M T := by
  letI : Nonempty S := ⟨T.shock T.root⟩
  obtain ⟨H,sol⟩ := (econ M).selection M.transition_sum test
  exact ⟨_,markov_of_bands M T H sol⟩

/-- Remark 2(iii). The continuous selector needs to satisfy (35) only on
the interval used by the operator. The individual flow bounds and endpoint
conditions involve only static quantities. -/
theorem floor_dependent {l u M₁ M₂ : ℝ} (lu : l < u) (hm : 0 ≤ M₁ ∧ 0 ≤ M₂)
    (hcap : ∀ s k, (econ M).g₁ s k ≤ (1-M.beta)*M₁ ∧ (econ M).g₂ s k ≤ (1-M.beta)*M₂)
    (low : ∀ s, (econ M).g₁ s l + M.beta*M₁ < 0)
    (high : ∀ s, (econ M).g₂ s u + M.beta*M₂ < 0)
    {η : ℝ → ℝ} (cη : ContinuousOn η (Icc l u))
    (bη : ∀ k ∈ Icc l u, η k ∈ Icc (0:ℝ) 1)
    (signs : (econ M).FloorSigns (Icc l u) η) : MarkovExists M T := by
  letI : Nonempty S := ⟨T.shock T.root⟩
  have hc : Continuous (η ∘ clamp l u) :=
    cη.comp_continuous (clamp_continuous l u) (clamp_mem lu.le)
  have hs : (econ M).FloorSigns (Icc l u) (η ∘ clamp l u) := by
    intro s k hk
    simp only [Function.comp_apply,clamp_fixed hk]
    exact signs s k hk
  obtain ⟨ψ,φ,_,_,hp,hψ,hφ,hg⟩ := (econ M).local_factors (convex_Icc _ _) hc
    (fun k => bη _ (clamp_mem lu.le k)) hs
  obtain ⟨H,sol⟩ := (econ M).selection_local M.transition_sum lu hm hcap low high hp hψ hφ
    (fun s => (hg s).2)
  exact ⟨_,markov_of_bands M T H sol⟩

/-- Corollary 1(i). -/
theorem corollary1_i (h : 1 ≤ 1/M.gamma false + 1/M.gamma true) : MarkovExists M T :=
  theorem2 M T (eligible_of_sum (one_div_pos.mpr (M.gamma_pos false))
    (one_div_pos.mpr (M.gamma_pos true)) (econ M).static_eq h)

/-- Corollary 1(ii), using the normalized resource/taste coefficient (31). -/
theorem corollary1_ii (h : ∀ s t, (econ M).τ s = (econ M).τ t) : MarkovExists M T :=
  theorem2 M T (eligible_of_constant (one_div_pos.mpr (M.gamma_pos false))
    (one_div_pos.mpr (M.gamma_pos true)) (econ M).static_eq h)

omit [TopologicalSpace S] [DiscreteTopology S] in
/-- Corollary 1(iii), with the sharp converse for the test. -/
theorem test_iff_common (he : M.gamma false = M.gamma true) (h : 2 < M.gamma false) :
    Test M ↔ ∀ s t, (M.taste true s / M.taste false s) / (M.taste true t / M.taste false t) ≤
      (M.gamma false / (M.gamma false - 2)) ^ (2*M.gamma false) := by
  have hs : Static (1/M.gamma false) (1/M.gamma true) (econ M).τ (econ M).χ := (econ M).static_eq
  unfold Test
  rw [← he] at hs ⊢
  rw [eligible_iff_common h (econ M).τ_pos hs]
  simp only [TwoSharing.Economy.τ,econ,← he,sub_self, Real.rpow_zero,mul_one]

theorem corollary1_iii (he : M.gamma false = M.gamma true) (h : 2 < M.gamma false)
    (hs : ∀ s t, (M.taste true s / M.taste false s) / (M.taste true t / M.taste false t) ≤
      (M.gamma false / (M.gamma false - 2)) ^ (2*M.gamma false)) :
    MarkovExists M T := theorem2 M T ((test_iff_common M he h).mpr hs)

omit [TopologicalSpace S] [DiscreteTopology S] in
/-- Corollary 1(iv), with the sharp converse for the test. -/
theorem test_iff_spread (h : 1/M.gamma false + 1/M.gamma true < 1) :
    Test M ↔ ∀ s t, (econ M).τ s / (econ M).τ t ≤
      threshold (1/M.gamma false) (1/M.gamma true) :=
  eligible_iff_spread (one_div_pos.mpr (M.gamma_pos false)) (one_div_pos.mpr (M.gamma_pos true))
    h (econ M).τ_pos (econ M).static_eq

theorem corollary1_iv (h : 1/M.gamma false + 1/M.gamma true < 1)
    (hs : ∀ s t, (econ M).τ s / (econ M).τ t ≤
      threshold (1/M.gamma false) (1/M.gamma true)) :
    MarkovExists M T := theorem2 M T ((test_iff_spread M h).mpr hs)

/-- The common-exponent, state-independent subcase needs no upper bound. -/
theorem common_constant (he : M.gamma false = M.gamma true)
    (ht : ∀ h s, M.taste h s = 1) : MarkovExists M T := by
  apply corollary1_ii
  intro s t
  simp [TwoSharing.Economy.τ,econ,he,ht]

omit [TopologicalSpace S] [DiscreteTopology S] in
lemma policy_congr (N : Model.Economy Bool S) (he : econ N = econ M) (H : S → Band) :
    policy N H = policy M H := by
  have hc : c N = c M := by unfold c; rw [he]
  have hg : N.gamma = M.gamma := by
    funext h
    cases h
    · exact congrArg TwoSharing.Economy.γ₁ he
    · exact congrArg TwoSharing.Economy.γ₂ he
  have ht : N.taste = M.taste := by
    funext h
    cases h
    · exact congrArg TwoSharing.Economy.θ₁ he
    · exact congrArg TwoSharing.Economy.θ₂ he
  unfold policy post m
  rw [hc,hg,ht]

/-- Theorem 2 with the quantifier order of the pledgeable-share assertion.
The reduced primitives `econ N` retain total resources and both floors but
discard the individual division of the pledgeable amount. The initial weight
is chosen separately for each division and initial shock. -/
theorem theorem2_uniform [Nonempty S] (test : Test M) :
    ∃ P, Continuous P ∧ (∀ y, ValidObservation (P y)) ∧
      ∀ N : Model.Economy Bool S, econ N = econ M → ∀ U : EventTree N J,
      ∃ z, PaperCE.Equilibrium N U z ∧ Represents N U P z := by
  obtain ⟨H,sol⟩ := (econ M).selection M.transition_sum test
  refine ⟨policy M H, policy_cont M H, valid_policy M H, ?_⟩
  intro N he U
  rw [← policy_congr M N he H]
  exact (markov_of_bands N U H (by rw [he]; exact sol)).2.2

/-- Corollary 1(ii) also covers arbitrary exponents with constant
aggregate resources and constant tastes. -/
theorem constant_resources (ht : ∀ h s t, M.taste h s = M.taste h t)
    (hE : ∀ s t, M.resources s = M.resources t) : MarkovExists M T := by
  apply corollary1_ii
  intro s t
  simp only [TwoSharing.Economy.τ,econ]
  rw [ht true s t, ht false s t, hE s t]

omit [TopologicalSpace S] [DiscreteTopology S] in
lemma absorbing_of_self {s : S} (h : M.transition s s = 1) : (econ M).data.Absorbing s := by
  classical
  have he : ∑ t ∈ Finset.univ.erase s, M.transition s t = 0 := by
    have he := Finset.sum_erase_add _ (M.transition s) (Finset.mem_univ s)
    rw [h,M.transition_sum] at he
    linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => M.transition_nonneg s t)).mp he
  intro X
  change ∑ t, M.transition s t * X t = X s
  rw [Finset.sum_eq_single s, h, one_mul]
  · intro t ht hne
    rw [hz t (Finset.mem_erase.mpr ⟨hne,ht⟩), zero_mul]
  · simp

/-- A directed edge in the subgraph on nonabsorbing states. -/
def edge (s t : S) := M.transition s s ≠ 1 ∧ M.transition t t ≠ 1 ∧ 0 < M.transition s t

omit [TopologicalSpace S] [DiscreteTopology S] in
lemma ranked_of_acyclic (ha : ∀ s, ¬ Relation.TransGen (edge M) s s) :
    ∃ rank, (econ M).data.Ranked rank := by
  classical
  let A := fun s => Finset.univ.filter (Relation.TransGen (edge M) s)
  let rank := fun s => if M.transition s s = 1 then 0 else (A s).card + 1
  refine ⟨rank, ?_⟩
  intro s
  by_cases hs : M.transition s s = 1
  · exact Or.inl (absorbing_of_self M hs)
  right
  intro t ht
  change M.transition s t ≠ 0 at ht
  by_cases h : M.transition t t = 1
  · simp [rank,hs,h]
  have hed : Relation.TransGen (edge M) s t := .single
    ⟨hs,h,lt_of_le_of_ne (M.transition_nonneg s t) (Ne.symm ht)⟩
  have hsub : A t ⊂ A s := by
    constructor
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hed.trans (Finset.mem_filter.mp hu).2⟩
    · intro hle
      exact ha t (Finset.mem_filter.mp (hle (Finset.mem_filter.mpr
        ⟨Finset.mem_univ t,hed⟩))).2
  simpa [rank,hs,h] using Finset.card_lt_card hsub

/-- Theorem 3 directly in terms of absence of nonempty directed cycles. -/
theorem theorem3_acyclic (ha : ∀ s, ¬ Relation.TransGen (edge M) s s) : MarkovExists M T := by
  obtain ⟨rank,hr⟩ := ranked_of_acyclic M ha
  exact theorem3 M T hr

end TwoPath
end MarkovEquilibrium
