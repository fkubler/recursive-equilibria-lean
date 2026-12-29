import MarkovEquilibrium.Revision.BranchData

/-!
# Lemma 9 and the local branch budget function

Generic.branch_map supplies the implicit function and compactness
arguments under condition (N). Its coordinate x represents incoming
marginal values 1/x³ here, so we apply it to x = λ^(1/3). This is only
a change of parameters, independent of the real exponent γ.
-/
noncomputable section
namespace MarkovEquilibrium.Revision.Branches
open Model FinitePrimitives Branch Filter Topology
set_option maxHeartbeats 1200000
variable [P : Data]

def ConditionN : Prop :=
  ∃ (w : Bool → Triple) (c ν : Bool → Plan),
    (∀ i, BranchCondition (base i) (w i) (c i) (ν i)) ∧
    ∃ h, c true h 1 ≠ c false h 1

def Selected (l : Triple) (z : Bool → BranchResult) : Prop :=
  (∀ i b, Clears i l b ↔ b = z i) ∧ (∀ i h, 0 < W i (z i) h) ∧
  ∃ h, (z true).2 h 1 ≠ (z false).2 h 1

/-- Lemma 9. A simultaneous C¹ choice on a full neighbourhood of the
unnormalized weight vector (1,1,1), with uniqueness on that neighbourhood. -/
theorem lemma9 (hn : ConditionN) :
    ∃ σ : Triple → Bool → BranchResult,
      ∀ᶠ l in 𝓝 (1:Triple), (∀ h, 0 < l h) ∧ ContDiffAt ℝ 1 σ l ∧ Selected l (σ l) := by
  obtain ⟨w,c,ν,hn,a,ha⟩ := hn
  let x : Triple → Triple := fun l h => l h ^ (((3 : ℕ) : ℝ)⁻¹)
  have hx : ContDiffAt ℝ 1 x 1 := by
    apply contDiffAt_pi.mpr
    intro h
    exact (contDiffAt_pi.mp (contDiffAt_id (x := (1:Triple))) h).rpow_const_of_ne one_ne_zero
  have he : x 1 = 1 := by funext h; simp [x]
  choose f hf hf0 hg using fun i => Generic.branch_map (base i) (w i) (c i) (ν i) (hn i)
  let σ : Triple → Bool → BranchResult := fun l i => f i (x l)
  have hσ : ContDiffAt ℝ 1 σ 1 := by
    apply contDiffAt_pi.mpr
    intro i
    exact (show ContDiffAt ℝ 1 (f i) (x 1) by rw [he]; exact hf i).comp _ hx
  have he' (i : Bool) : σ 1 i = ((expPrice (w i)).val,c i) := by
    unfold σ
    rw [he,hf0]
  have hd : ∀ᶠ l in 𝓝 (1:Triple), (σ l true).2 a 1 ≠ (σ l false).2 a 1 := by
    have ht : Continuous (fun b : Bool → BranchResult => (b true).2 a 1 - (b false).2 a 1) :=
      by fun_prop
    have hne : (σ 1 true).2 a 1 - (σ 1 false).2 a 1 ≠ 0 := by
      rw [he',he']; exact sub_ne_zero.mpr ha
    exact ((ht.continuousAt.comp hσ.continuousAt).eventually_ne hne).mono
      fun _ h => sub_ne_zero.mp h
  have hw : ∀ᶠ l in 𝓝 (1:Triple), ∀ i h, 0 < W i (σ l i) h := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro h
    have ht : Continuous (fun b : Bool → BranchResult => W i (b i) h) := by
      simp [W,Fin.sum_univ_succ]
      fun_prop
    have hp : 0 < W i (σ 1 i) h := by
      rw [W_eq,he']
      exact (hn i).elsewhere_slack h 0 (by simp)
    exact (ht.continuousAt.comp hσ.continuousAt).eventually (lt_mem_nhds hp)
  have hl : ∀ᶠ l in 𝓝 (1:Triple), ∀ h, 0 < l h := eventually_all.mpr fun h =>
    (continuous_apply h).continuousAt.eventually (lt_mem_nhds one_pos)
  have ht : Tendsto x (𝓝 (1:Triple)) (𝓝 1) := by
    simpa only [he] using hx.continuousAt.tendsto
  have hu : ∀ᶠ u in 𝓝 (1:Triple), ∀ h, (1/2:ℝ) < u h := eventually_all.mpr fun h =>
    (continuous_apply h).continuousAt.eventually (lt_mem_nhds (by norm_num))
  refine ⟨σ,?_⟩
  filter_upwards [hσ.eventually (by simp),hl,ht.eventually (eventually_all.mpr hg),hw,hd,
    ht.eventually hu] with l h1 h2 h3 h4 h5 h6
  refine ⟨h2,h1,?_,h4,a,h5⟩
  intro i b
  have heq : (Generic.marginal (base i) (x l)).val = fun h => (l h)⁻¹ := by
    funext h
    have hpow : x l h ^ 3 = l h := Real.rpow_inv_natCast_pow (h2 h).le (by decide)
    simp only [Generic.marginal,max_eq_right (h6 h).le,hpow,base,Pi.one_apply]
    rw [one_div]
  have hmarket : withMu (base i) (Generic.marginal (base i) (x l)) = inner i l h2 := by
    unfold inner withMu
    simp only [heq]
  have hclear := h3 i b
  rw [hmarket] at hclear
  exact ⟨fun ⟨_,h⟩ => hclear.mp h,fun h => ⟨h2,hclear.mpr h⟩⟩

def lambda (x : Triple) : Triple := fun h => (x h)^P.γ

lemma lambda_smooth : ContDiffAt ℝ 1 lambda 1 := by
  apply contDiffAt_pi.mpr
  intro h
  exact (contDiffAt_pi.mp (contDiffAt_id (x := (1:Triple))) h).rpow_const_of_ne one_ne_zero

lemma lambda_one : lambda 1 = 1 := by funext h; simp [lambda]

lemma net_smooth : ContDiff ℝ 1 net := by
  unfold net
  simp [Fin.sum_univ_succ]
  fun_prop

/-- A uniform ball for the branch solutions and a Lipschitz bound for
the post-root net purchases. Neither depends on κ. -/
theorem local_budget (hn : ConditionN) :
    ∃ (f : Triple → Bool → BranchResult) (δ L : ℝ), 0 < δ ∧ 0 ≤ L ∧
      (∀ x ∈ Metric.closedBall (1:Triple) δ, Selected (lambda x) (f x)) ∧
      (∀ x ∈ Metric.closedBall (1:Triple) δ, ∀ y ∈ Metric.closedBall (1:Triple) δ,
        dist (net (f x)) (net (f y)) ≤ L * dist x y) := by
  obtain ⟨σ,hσ⟩ := lemma9 hn
  let f : Triple → Bool → BranchResult := σ ∘ lambda
  have hc : ContDiffAt ℝ 1 f 1 := by
    apply ContDiffAt.comp _ _ lambda_smooth
    rw [lambda_one]
    exact hσ.self_of_nhds.2.1
  obtain ⟨L,s,hs,lip⟩ := (net_smooth.contDiffAt.comp (1:Triple) hc).exists_lipschitzOnWith
  have ht : Tendsto lambda (𝓝 (1:Triple)) (𝓝 1) :=
    by simpa only [lambda_one] using lambda_smooth.continuousAt.tendsto
  obtain ⟨δ,hd,hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((ht.eventually hσ).and (eventually_mem_set.mpr hs))
  exact ⟨f,δ,L,hd,L.2,fun x hx => (hδ hx).1.2.2,
    fun x hx y hy => lip.dist_le_mul _ (hδ hx).2 _ (hδ hy).2⟩

end MarkovEquilibrium.Revision.Branches
