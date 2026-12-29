import MarkovEquilibrium.Revision.StableData

/-!
# The compactness argument in Step 15 of Appendix B.4

Only finitely many primitive coordinates are perturbed. The unknowns
live on all finite strings of shocks, whose set is countable, even when
a perturbation changes the support of the transition matrix. Bounds on
the four coordinates and all constraints pass to the limit.
-/
noncomputable section
namespace MarkovEquilibrium.Revision.Stable
open Model Classical Set Filter Topology CanonicalTree PrimitiveBounds UniformTightness
set_option maxHeartbeats 1800000
variable {H S : Type*} [Fintype H] [Fintype S]
variable {M N : Economy H S} {A : ℕ → Economy H S} {s : S}

/-- Entrywise perturbations, allowing new nonzero transitions. -/
structure Near (M N : Economy H S) (ε : ℝ) : Prop where
  floor : ∀ i t, |N.floor i t - M.floor i t| < ε
  pledge : ∀ i t, |N.pledgeable i t - M.pledgeable i t| < ε
  taste : ∀ i t, |N.taste i t - M.taste i t| < ε
  β : |N.beta - M.beta| < ε
  γ : ∀ i, |N.gamma i - M.gamma i| < ε
  prob : ∀ t u, |N.transition t u - M.transition t u| < ε

structure Approaches (A : ℕ → Economy H S) (M : Economy H S) : Prop where
  floor : ∀ i t, Tendsto (fun n => (A n).floor i t) atTop (𝓝 (M.floor i t))
  pledge : ∀ i t, Tendsto (fun n => (A n).pledgeable i t) atTop (𝓝 (M.pledgeable i t))
  taste : ∀ i t, Tendsto (fun n => (A n).taste i t) atTop (𝓝 (M.taste i t))
  β : Tendsto (fun n => (A n).beta) atTop (𝓝 M.beta)
  γ : ∀ i, Tendsto (fun n => (A n).gamma i) atTop (𝓝 (M.gamma i))
  prob : ∀ t u, Tendsto (fun n => (A n).transition t u) atTop (𝓝 (M.transition t u))

lemma approaches {ε : ℕ → ℝ} (ht : Tendsto ε atTop (𝓝 0)) (h : ∀ n, Near M (A n) (ε n)) :
    Approaches A M := by
  have lim (f : ℕ → ℝ) (y : ℝ) (hf : ∀ n, |f n - y| < ε n) : Tendsto f atTop (𝓝 y) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hd
    filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn
    rw [Real.dist_eq]
    exact (hf n).trans hn
  exact ⟨fun i t => lim _ _ fun n => (h n).floor i t,fun i t => lim _ _ fun n => (h n).pledge i t,
    fun i t => lim _ _ fun n => (h n).taste i t,lim _ _ fun n => (h n).β,
    fun i => lim _ _ fun n => (h n).γ i,fun t u => lim _ _ fun n => (h n).prob t u⟩

namespace Approaches
variable (a : Approaches A M)
include a

lemma subseq {φ : ℕ → ℕ} (h : StrictMono φ) : Approaches (A ∘ φ) M :=
  ⟨fun i t => (a.floor i t).comp h.tendsto_atTop,
    fun i t => (a.pledge i t).comp h.tendsto_atTop,fun i t => (a.taste i t).comp h.tendsto_atTop,
    a.β.comp h.tendsto_atTop,fun i => (a.γ i).comp h.tendsto_atTop,
    fun t u => (a.prob t u).comp h.tendsto_atTop⟩

lemma probability (s : S) (l : List S) :
    Tendsto (fun n => mass (A n) s l) atTop (𝓝 (mass M s l)) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons t l ih => exact ih.mul (a.prob (l.headD s) t)

lemma resources (t : S) :
    Tendsto (fun n => (A n).resources t) atTop (𝓝 (M.resources t)) :=
  tendsto_finset_sum _ fun i _ => (a.floor i t).add (a.pledge i t)

lemma cap : Tendsto (fun n => resourceCap (A n)) atTop (𝓝 (resourceCap M)) :=
  tendsto_const_nhds.add (tendsto_finset_sum _ fun t _ => a.resources t)

lemma raw (i : H) : Tendsto (fun n => rawCap (A n) i) atTop (𝓝 (rawCap M i)) :=
  tendsto_const_nhds.add (tendsto_finset_sum _ fun t _ => a.cap.mul
    ((a.floor i t).rpow (a.γ i).neg (.inl (M.floor_pos i t).ne')))

lemma surplus (i : H) : Tendsto (fun n => surplusCap (A n) i) atTop (𝓝 (surplusCap M i)) :=
  (tendsto_const_nhds.add (tendsto_finset_sum _ fun t _ => a.taste i t)).mul (a.raw i)

lemma state (i : H) (t : S) :
    Tendsto (fun n => stateCap (A n) i t) atTop (𝓝 (stateCap M i t)) :=
  ((a.surplus i).div (tendsto_const_nhds.sub a.β) (sub_pos.mpr M.beta_lt_one).ne').div
    (a.taste i t) (M.taste_pos i t).ne'

lemma lower (i : H) (t : S) :
    Tendsto (fun n => consumptionFloor (A n) i t) atTop (𝓝 (consumptionFloor M i t)) := by
  have hp := stateCap_pos M i t
  have he := M.floor_pos i t
  unfold consumptionFloor
  exact ((a.floor i t).div_const 2).min (((a.floor i t).div
    (tendsto_const_nhds.mul ((a.state i t).add tendsto_const_nhds)) (by positivity)).rpow
    (tendsto_const_nhds.div (a.γ i) (M.gamma_pos i).ne') (.inl (by positivity)))

lemma uniform (i : H) : Tendsto (fun n => uniformConsumptionFloor (A n) i) atTop
    (𝓝 (uniformConsumptionFloor M i)) := by
  have h : 0 ≤ ∑ t, (consumptionFloor M i t)⁻¹ :=
    Finset.sum_nonneg fun t _ => (inv_pos.mpr (consumptionFloor_pos M i t)).le
  unfold uniformConsumptionFloor
  exact tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_finset_sum _ fun t _ =>
    (a.lower i t).inv₀ (consumptionFloor_pos M i t).ne')) (by positivity)

lemma wealth (i : H) : Tendsto (fun n => wealthCap (A n) i) atTop (𝓝 (wealthCap M i)) :=
  (a.cap.rpow (a.γ i) (.inl (resourceCap_pos M).ne')).mul
    (tendsto_const_nhds.add (tendsto_finset_sum _ fun t _ => a.state i t))

lemma dividend : Tendsto (fun n => dividendCap (A n)) atTop (𝓝 (dividendCap M)) :=
  tendsto_const_nhds.add (tendsto_finset_sum _ fun i _ => a.wealth i)

lemma slack (t : S) : Tendsto (fun n => (A n).slack t) atTop (𝓝 (M.slack t)) :=
  tendsto_finset_sum _ fun i _ => a.pledge i t

lemma slack_lower : Tendsto (fun n => slackFloor (A n)) atTop (𝓝 (slackFloor M)) := by
  have h : 0 ≤ ∑ t, (M.slack t)⁻¹ :=
    Finset.sum_nonneg fun t _ => (inv_pos.mpr (M.pledgeable_sum_pos t)).le
  unfold slackFloor
  exact tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_finset_sum _ fun t _ =>
    (a.slack t).inv₀ (M.pledgeable_sum_pos t).ne')) (by positivity)

lemma K_lim : Tendsto (fun n => K (A n)) atTop (𝓝 (K M)) :=
  a.dividend.div a.slack_lower (slackFloor_pos M).ne'

end Approaches

variable {X : ℕ → Vec H S} {x : Vec H S}

lemma limits (h : Tendsto X atTop (𝓝 x)) :
    (∀ l, Tendsto (fun n => p (X n) l) atTop (𝓝 (p x l))) ∧
    (∀ l i, Tendsto (fun n => c (X n) l i) atTop (𝓝 (c x l i))) ∧
    (∀ l i, Tendsto (fun n => W (X n) l i) atTop (𝓝 (W x l i))) ∧
    (∀ l i, Tendsto (fun n => D (X n) l i) atTop (𝓝 (D x l i))) := by
  have hl := tendsto_pi_nhds.mp h
  exact ⟨fun l => (hl l).fst_nhds,fun l => tendsto_pi_nhds.mp (hl l).snd_nhds.fst_nhds,
    fun l => tendsto_pi_nhds.mp (hl l).snd_nhds.snd_nhds.fst_nhds,fun l => tendsto_pi_nhds.mp (hl l).snd_nhds.snd_nhds.snd_nhds⟩

lemma test_closed (h : Tendsto X atTop (𝓝 x)) (hg : ∀ n, Test (X n)) : Test x := by
  obtain ⟨hp,hc,hw,_⟩ := limits h
  intro a b t pa pb wa wb i
  have la : ∀ᶠ n in atTop, ∀ j, 0 < W (X n) [a] j :=
    eventually_all.mpr fun j => (hw _ j).eventually (lt_mem_nhds (wa j))
  have lb : ∀ᶠ n in atTop, ∀ j, 0 < W (X n) [b] j :=
    eventually_all.mpr fun j => (hw _ j).eventually (lt_mem_nhds (wb j))
  apply tendsto_nhds_unique_of_eventuallyEq (hc _ _) (hc _ _)
  filter_upwards [(hp _).eventually (lt_mem_nhds pa),(hp _).eventually (lt_mem_nhds pb),la,lb]
    with n p₁ p₂ w₁ w₂
  exact hg n a b t p₁ p₂ w₁ w₂ i

/-- The limiting system remains valid even when some positive-probability
histories along the approximating sequence become impossible. -/
theorem graph_closed (ha : Approaches A M) (hx : Tendsto X atTop (𝓝 x))
    (hg : ∀ n, Graph (A n) s (X n)) : Graph M s x := by
  obtain ⟨hp,hc,hw,hd⟩ := limits hx
  have hlow (l i) : uniformConsumptionFloor M i ≤ c x l i :=
    le_of_tendsto_of_tendsto' (ha.uniform i) (hc l i) fun n => ((hg n).cons l i).1
  have hu (l i) : Tendsto (fun n => U (A n) s (X n) l i) atTop (𝓝 (U M s x l i)) :=
    (((ha.β.pow _).mul (ha.probability s l)).mul (ha.taste i _)).mul
      ((hc l i).rpow (ha.γ i).neg (.inl ((uniformConsumptionFloor_pos M i).trans_le (hlow l i)).ne'))
  have hdiff (l : List S) (t : S) (i : H)
      (hne : U M s x (t::l) i * p x l ≠ U M s x l i * p x (t::l)) :
      ∀ᶠ n in atTop, U (A n) s (X n) (t::l) i * p (X n) l ≠
        U (A n) s (X n) l i * p (X n) (t::l) :=
    ((((hu _ i).mul (hp _)).sub ((hu _ i).mul (hp _))).eventually_ne (sub_ne_zero.mpr hne)).mono
      fun _ h => sub_ne_zero.mp h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,test_closed hx fun n => (hg n).test⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hp []) tendsto_const_nhds
      (Eventually.of_forall fun n => (hg n).unit)
  · intro l
    exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (hp l) fun n => ((hg n).price l).1,
      le_of_tendsto_of_tendsto' (hp l) ha.K_lim fun n => ((hg n).price l).2⟩
  · intro l i
    exact ⟨hlow l i, le_of_tendsto_of_tendsto' (hc l i) ha.cap fun n => ((hg n).cons l i).2⟩
  · intro l i
    exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (hw l i) fun n => ((hg n).wealth l i).1,
      le_of_tendsto_of_tendsto' (hw l i) (ha.dividend.mul (hp l)) fun n => ((hg n).wealth l i).2⟩
  · intro l i
    exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (hd l i) fun n => ((hg n).div l i).1,
      le_of_tendsto_of_tendsto' (hd l i) (ha.dividend.mul (hp l)) fun n => ((hg n).div l i).2⟩
  · intro l
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hp l).mul (tendsto_finset_sum _ fun i _ => hc l i)) ((hp l).mul (ha.resources _))
      (Eventually.of_forall fun n => (hg n).clear l)
  · intro i
    exact tendsto_nhds_unique_of_eventuallyEq (hw _ i) (hd _ i)
      (Eventually.of_forall fun n => (hg n).budget i)
  · intro l i
    exact tendsto_nhds_unique_of_eventuallyEq (hw l i)
      (((hp l).mul ((hc l i).sub (ha.floor i _))).add (tendsto_finset_sum _ fun t _ => hw (t::l) i))
      (Eventually.of_forall fun n => (hg n).balance l i)
  · intro l i
    exact tendsto_nhds_unique_of_eventuallyEq (hd l i)
      (((hp l).mul (ha.pledge i _)).add (tendsto_finset_sum _ fun t _ => hd (t::l) i))
      (Eventually.of_forall fun n => (hg n).payout l i)
  · intro l t i
    exact le_of_tendsto_of_tendsto' ((hu _ i).mul (hp _)) ((hu _ i).mul (hp _))
      fun n => (hg n).euler l t i
  · intro l t i
    apply or_iff_not_imp_left.mpr
    intro hne
    exact tendsto_nhds_unique_of_eventuallyEq (hw (t::l) i) tendsto_const_nhds
      ((hdiff l t i hne).mono fun n h => ((hg n).comp l t i).resolve_left h)
  · intro l t
    by_contra! h
    obtain ⟨n,hn⟩ := (eventually_all.mpr fun i => hdiff l t i (h i)).exists
    obtain ⟨i,hi⟩ := (hg n).attains l t
    exact hn i hi

/-- A single compact product contains all four coordinates on all
histories eventually. The cap for each wealth is taken before passing
to the limit, so it remains valid when prices converge to zero. -/
theorem graph_subsequence (ha : Approaches A M) (hg : ∀ n, Graph (A n) s (X n)) :
    ∃ x, Graph M s x := by
  let hi : Vec H S := fun _ =>
    (K M + 1,fun _ => resourceCap M + 1,fun _ => dividendCap M * K M + 1,
      fun _ => dividendCap M * K M + 1)
  have hb : ∀ᶠ n in atTop, X n ∈ Icc (0:Vec H S) hi := by
    filter_upwards [ha.K_lim.eventually (gt_mem_nhds (lt_add_one _)),
      ha.cap.eventually (gt_mem_nhds (lt_add_one _)),
      (ha.dividend.mul ha.K_lim).eventually (gt_mem_nhds (lt_add_one _))]
      with n hK hr hd
    have hu (l : List S) : dividendCap (A n) * p (X n) l ≤ dividendCap M * K M + 1 :=
      (mul_le_mul_of_nonneg_left ((hg n).price l).2 (dividendCap_pos _).le).trans hd.le
    constructor
    · intro l
      exact ⟨((hg n).price l).1,fun i =>
        (uniformConsumptionFloor_pos (A n) i).le.trans ((hg n).cons l i).1,
        fun i => ((hg n).wealth l i).1, fun i => ((hg n).div l i).1⟩
    · intro l
      exact ⟨((hg n).price l).2.trans hK.le, fun i => ((hg n).cons l i).2.trans hr.le,
        fun i => ((hg n).wealth l i).2.trans (hu l), fun i => ((hg n).div l i).2.trans (hu l)⟩
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  exact ⟨x,graph_closed (ha.subseq hφ) hx fun k => hg (φ k)⟩

/-- Exclusion persists for all small primitive perturbations, including
ones with strictly more possible histories. -/
theorem excluded_near (h : ¬ ∃ x, Graph M s x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : Economy H S, Near M N ε → ¬ ∃ x, Graph N s x := by
  by_contra! hn
  let ε : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose A hA hX using fun n => hn (ε n) (by unfold ε; positivity)
  choose X hg using hX
  exact h (graph_subsequence (approaches hε hA) hg)

/-- Mix the old transition matrix with a small uniform draw. Every other
primitive is held fixed. -/
theorem positive_near [Nonempty S] (M : Economy H S) {ε : ℝ} (he : 0 < ε) :
    ∃ N : Economy H S, Near M N ε ∧ (∀ t u, 0 < N.transition t u) ∧
      N.floor = M.floor ∧ N.pledgeable = M.pledgeable ∧ N.taste = M.taste ∧
      N.beta = M.beta ∧ N.gamma = M.gamma := by
  let a := min (ε/2) (1/2)
  have ha : 0 < a := lt_min (half_pos he) (by norm_num)
  have ha' : a < ε := (min_le_left _ _).trans_lt (half_lt_self he)
  have h1 : a ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let d : ℝ := Fintype.card S
  have hd : 1 ≤ d := by
    unfold d
    exact_mod_cast Fintype.card_pos (α := S)
  have hd0 := one_pos.trans_le hd
  let P (t u : S) := (1-a) * M.transition t u + a/d
  have hp (t u) : 0 < P t u := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr h1) (M.transition_nonneg _ _)) (div_pos ha hd0)
  have hrow (t : S) : ∑ u, P t u = 1 := by
    simp only [P,Finset.sum_add_distrib,← Finset.mul_sum,M.transition_sum,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    change (1-a)*1 + d*(a/d) = 1
    rw [mul_div_cancel₀ _ hd0.ne']
    ring
  let N : Economy H S := { M with transition := P, transition_nonneg := fun t u => (hp t u).le,
                                      transition_sum := hrow }
  refine ⟨N,?_,hp,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [N,he]
  intro t u
  have hu : M.transition t u ≤ 1 := (Finset.single_le_sum (f := M.transition t)
    (fun v _ => M.transition_nonneg _ _) (Finset.mem_univ u)).trans_eq (M.transition_sum t)
  change |(1-a)*M.transition t u + a/d - M.transition t u| < ε
  rw [abs_lt]
  have hu' : a/d ≤ a := div_le_self ha.le hd
  constructor <;> linarith only [ha',hu',div_pos ha hd0,mul_le_of_le_one_right ha.le hu,
    mul_nonneg ha.le (M.transition_nonneg t u)]

end MarkovEquilibrium.Revision.Stable
