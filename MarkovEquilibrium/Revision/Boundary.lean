import MarkovEquilibrium.Revision.BoundaryEnergy

/-! Lemmas 3 and 5 for actual auxiliary demand, including nonsmooth changes
of active formulas. We only need the derivative at an active point. -/

noncomputable section
open scoped BigOperators Topology
open Set Finset Filter
attribute [local instance] Classical.propDecidable

namespace MarkovEquilibrium.Revision.Boundary
open FinitePrimitives Model

private theorem secant {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (h : ∀ x ∈ Ico (0:ℝ) 1, ∃ g : ℝ → ℝ,
      Upper g x 0 ∧ g x = f x ∧ ∃ᶠ y in 𝓝[>] x, g y = f y) :
    f 1 ≤ f 0 := by
  let B := fun _ : ℝ => f 0
  have hh : ∀ x ∈ Ico (0:ℝ) 1, ∀ b, 0 < b → ∃ᶠ y in 𝓝[>] x, slope f x y < b := by
    intro x hx b hb
    obtain ⟨g,⟨d,hg,hdr⟩,he,hfreq⟩ := h x hx
    have hev := ((hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsGT_le_nhdsNE x)).eventually
      (gt_mem_nhds (hdr.trans_lt hb))
    refine (hfreq.and_eventually hev).mono ?_
    intro y hy
    have hlt : slope g x y < b := hy.2
    rwa [slope_def_field, hy.1, he, ← slope_def_field] at hlt
  exact image_le_of_liminf_slope_right_le_deriv_boundary
    (B := B) (B' := fun _ => 0) hc le_rfl continuous_const.continuousOn
    (fun x _ => (hasDerivAt_const x (f 0)).hasDerivWithinAt) hh (by simp)

variable {H N : Type*} [Fintype H] [Fintype N]

theorem active (M : FiniteEconomy H N) (P : ℝ → PriceDomain N)
    (hP : Continuous P) (x : ℝ) :
    ∃ b : ConsistentBranch M, branchDemand M b.val (P x) = demand M (P x) ∧
      ∃ᶠ y in 𝓝[>] x, branchDemand M b.val (P y) = demand M (P y) := by
  have h : ∃ b : ConsistentBranch M,
      ∃ᶠ y in 𝓝[>] x, branchDemand M b.val (P y) = demand M (P y) := by
    by_contra hn
    have hne : ∀ᶠ y in 𝓝[>] x, ∀ b : ConsistentBranch M,
        branchDemand M b.val (P y) ≠ demand M (P y) := by
      rw [Filter.eventually_all]
      intro b
      exact not_frequently.mp (fun hb => hn ⟨b,hb⟩)
    obtain ⟨y,hy⟩ := hne.exists
    obtain ⟨b,hb⟩ := (finite_demand_from_primitives M).2 (P y) |>.2.2.2
    exact hy b hb
  obtain ⟨b,hb⟩ := h
  exact ⟨b,tendsto_nhds_unique_of_frequently_eq
    ((branchDemand_continuous M b.val).comp hP).continuousAt.continuousWithinAt
    ((demand_continuous M).comp hP).continuousAt.continuousWithinAt hb,hb⟩

/-- The affine line segment in p^q, extended outside the unit interval by
truncating its coordinates away from zero. -/
def line (x y : PriceDomain N) (q t : ℝ) (i : N) :=
  max (min (x.val i ^ q) (y.val i ^ q) / 2)
    (y.val i ^ q + t * (x.val i ^ q - y.val i ^ q))

omit [Fintype N] in
theorem line_pos (x y : PriceDomain N) (q t : ℝ) (i : N) : 0 < line x y q t i :=
  lt_of_lt_of_le (div_pos (lt_min (Real.rpow_pos_of_pos (x.property i) _)
    (Real.rpow_pos_of_pos (y.property i) _)) (by norm_num)) (le_max_left _ _)

omit [Fintype N] in
theorem line_lt (x y : PriceDomain N) (q : ℝ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i : N) :
    min (x.val i ^ q) (y.val i ^ q)/2 < y.val i ^ q + t*(x.val i ^ q-y.val i ^ q) := by
  have hm : 0 < min (x.val i ^ q) (y.val i ^ q) :=
    lt_min (Real.rpow_pos_of_pos (x.property i) _) (Real.rpow_pos_of_pos (y.property i) _)
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left (x.val i ^ q) (y.val i ^ q)) ht.1
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right (x.val i ^ q) (y.val i ^ q))
    (sub_nonneg.mpr ht.2)
  linarith only [hm,h₁,h₂]

def path (x y : PriceDomain N) (q t : ℝ) : PriceDomain N :=
  ⟨fun i => line x y q t i ^ q⁻¹, fun i => Real.rpow_pos_of_pos (line_pos x y q t i) _⟩

omit [Fintype N] in
theorem path_cont (x y : PriceDomain N) (q : ℝ) : Continuous (path x y q) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have h : Continuous (fun t => line x y q t i) := by unfold line; fun_prop
  exact h.rpow_const (fun t => Or.inl (line_pos x y q t i).ne')

omit [Fintype N] in
theorem path_power (x y : PriceDomain N) {q : ℝ} (hq : 0 < q)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (i : N) :
    (path x y q t).val i ^ q = (1-t)*y.val i^q + t*x.val i^q := by
  change (line x y q t i ^ q⁻¹) ^ q = _
  rw [Real.rpow_inv_rpow (line_pos x y q t i).le hq.ne',line,max_eq_right (line_lt x y q ht i).le]
  ring

omit [Fintype N] in
theorem path_deriv (x y : PriceDomain N) {q : ℝ} (hq : 0 < q)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ v : N → ℝ,
      (∀ i, HasDerivAt (fun s => (path x y q s).val i) ((path x y q t).val i * v i) t) ∧
      ∀ i, x.val i^q-y.val i^q = q * (path x y q t).val i ^ q * v i := by
  let u := fun i => x.val i ^ q - y.val i ^ q
  refine ⟨fun i => q⁻¹ * (u i / line x y q t i),?_,?_⟩
  · intro i
    have ha : HasDerivAt (fun s => y.val i ^ q + s * u i) (u i) t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (u i)).const_add (y.val i ^ q)
    have hb : HasDerivAt (fun s => line x y q s i) (u i) t := by
      apply ha.congr_of_eventuallyEq
      filter_upwards [ha.continuousAt.eventually (lt_mem_nhds (line_lt x y q ht i))] with s hs
      exact max_eq_right (le_of_lt hs)
    have hc : HasDerivAt (fun s => line x y q s i)
        (line x y q t i * (u i / line x y q t i)) t := by
      rw [mul_div_cancel₀ _ (line_pos x y q t i).ne']
      exact hb
    exact deriv_pow hc (line_pos x y q t i) q⁻¹
  · intro i
    change u i = q * (line x y q t i ^ q⁻¹) ^ q * (q⁻¹ * (u i / line x y q t i))
    rw [Real.rpow_inv_rpow (line_pos x y q t i).le hq.ne']
    field_simp [hq.ne',(line_pos x y q t i).ne']

theorem objective_cont (M : FiniteEconomy H N) (P : ℝ → PriceDomain N)
    (u D : N → ℝ) (q ε : ℝ) (hP : Continuous P) :
    Continuous (objective M P u D q ε (demand M)) := by
  have hc (i : N) : Continuous (fun s => (P s).val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp hP)
  have hd (h : H) (i : N) : Continuous (fun s => demand M (P s) h i) :=
    (continuous_apply i).comp ((continuous_apply h).comp ((demand_continuous M).comp hP))
  have hp (i : N) : Continuous (fun s => (P s).val i ^ (1-q)) :=
    (hc i).rpow_const (fun s => Or.inl ((P s).property i).ne')
  unfold objective
  apply Continuous.add
  · exact continuous_finset_sum _ fun h _ => continuous_finset_sum _ fun i _ =>
      continuous_const.mul ((hp i).mul (hd h i))
  · apply continuous_finset_sum
    intro i _
    exact (continuous_const.mul ((continuous_const.mul (hc i).sqrt).sub
      (continuous_const.mul continuous_id))).sub (continuous_const.mul ((hp i).mul continuous_const))

theorem objective_eq (M : FiniteEconomy H N) (P : ℝ → PriceDomain N)
    (u D : N → ℝ) (q ε s : ℝ) :
    objective M P u D q ε (demand M) s =
      ∑ i, (loss q ε (M.resources i) (∑ h, M.floor h i) *
        (2 * D i * Real.sqrt ((P s).val i) - (D i)^2*s) -
        u i * ((P s).val i ^ (1-q) * (M.resources i - ∑ h, demand M (P s) h i))) := by
  unfold objective
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [correction,← Finset.mul_sum]
  ring

def Energy (M : FiniteEconomy H N) (x y : PriceDomain N) (q ε : ℝ) : Prop :=
  (∑ i, loss q ε (M.resources i) (∑ h, M.floor h i) *
    (Real.sqrt (x.val i) - Real.sqrt (y.val i))^2) ≤
    ∑ i, (x.val i ^ q-y.val i ^ q) *
      (x.val i ^ (1-q) * (M.resources i - ∑ h, demand M x h i) -
       y.val i ^ (1-q) * (M.resources i - ∑ h, demand M y h i))

theorem energy (M : FiniteEconomy H N) (x y : PriceDomain N) (q ε K : ℝ)
    (hq : 0 < q) (hσ : ∀ h, 1-q ≤ 1/M.gamma h)
    (hK : 0 ≤ K) (hε : ε ≤ 1)
    (hρ : ∀ i, 0 ≤ loss q ε (M.resources i) (∑ h, M.floor h i))
    (hcase : ε = 0 ∨ ε = gain q K ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ h i, demand M (path x y q t) h i ≤ K * M.floor h i) :
    Energy M x y q ε := by
  let P := path x y q
  let u := fun i => x.val i ^ q-y.val i ^ q
  let D := fun i => Real.sqrt (x.val i) - Real.sqrt (y.val i)
  let f := objective M P u D q ε (demand M)
  have hf := objective_cont M P u D q ε (path_cont x y q)
  have h : f 1 ≤ f 0 := by
    apply secant hf.continuousOn
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
    obtain ⟨b,hb,hfreq⟩ := active M P (path_cont x y q) t
    obtain ⟨v,hp,hu⟩ := path_deriv x y hq ht'
    let g := objective M P u D q ε (branchDemand M b.val)
    have he : ∀ s, branchDemand M b.val (P s) = demand M (P s) → g s = f s := by
      intro s hs
      unfold g f objective
      rw [hs]
    refine ⟨g,?_,he t hb,hfreq.mono he⟩
    apply deriv_objective M b P u D v t q ε K hp hu hq.le hσ hK hε hρ
    rw [hb]
    exact hcase.imp_right fun hc => ⟨hc.1,hc.2 t ht'⟩
  have h₁ : P 1 = x := by
    apply Subtype.ext
    funext i
    have he := path_power x y hq (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp) i
    simp only [sub_self,zero_mul,zero_add,one_mul] at he
    exact (Real.rpow_left_inj ((P 1).property i).le (x.property i).le hq.ne').mp he
  have h₀ : P 0 = y := by
    apply Subtype.ext
    funext i
    have he := path_power x y hq (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp) i
    simp only [sub_zero,zero_mul,add_zero,one_mul] at he
    exact (Real.rpow_left_inj ((P 0).property i).le (y.property i).le hq.ne').mp he
  have hs := sub_nonpos.mpr h
  unfold f at hs
  rw [objective_eq,objective_eq,h₁,h₀,← Finset.sum_sub_distrib] at hs
  unfold Energy
  apply sub_nonpos.mp
  rw [← Finset.sum_sub_distrib]
  convert hs using 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp [u,D]
  ring

/-- Lemma 3, inequality (9). An upper bound on the maximal distortion
δ = 2q-1 suffices. The estimate holds even at equality in (8). -/
theorem lemma3 (M : FiniteEconomy H N) (x y : PriceDomain N) (q : ℝ)
    (hq : 0 < q) (hσ : ∀ h, 1-q ≤ 1/M.gamma h)
    (hd : ∀ i, (2*q-1)^2 * M.resources i ≤ M.resources i - ∑ h, M.floor h i) :
    Energy M x y q 0 := by
  refine energy M x y q 0 0 hq hσ le_rfl zero_le_one ?_ (Or.inl rfl)
  intro i
  unfold loss
  linarith only [hd i]

/-- Lemma 5. The improvement is uniform over economies and node sets. -/
theorem lemma5 (M : FiniteEconomy H N) (x y : PriceDomain N) (q K : ℝ)
    (hq : 1/2 < q) (hσ : ∀ h, 1-q ≤ 1/M.gamma h)
    (hd : ∀ i, (2*q-1)^2 * M.resources i ≤ M.resources i - ∑ h, M.floor h i)
    (hK : 0 ≤ K) (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ h i,
      demand M (path x y q t) h i ≤ K * M.floor h i) :
    0 < gain q K ∧ Energy M x y q (gain q K) := by
  refine ⟨gain_pos hq hK, energy M x y q _ K (by linarith) hσ hK
    (gain_le_one hK) ?_ (Or.inr ⟨rfl,hb⟩)⟩
  intro i
  have hh := mul_nonneg (gain_pos hq hK).le
    (Finset.sum_nonneg (s := Finset.univ) fun h _ => M.floor_nonneg h i)
  unfold loss
  linarith only [hd i,hh]

theorem demand_unique (M : FiniteEconomy H N) (x : PriceDomain N) (c ν : H → N → ℝ)
    (hc : FiniteKKT M x.val c ν) : demand M x = c := by
  obtain ⟨ν', hν'⟩ := demand_has_kkt M x
  exact finiteKKT_consumption_unique M _ _ _ _ _ hν' hc

/-- The uniqueness conclusion of Lemma 3. -/
theorem lemma3_unique (M : FiniteEconomy H N) (q : ℝ)
    (hq : 0 < q) (hσ : ∀ h, 1-q ≤ 1/M.gamma h)
    (hd : ∀ i, (2*q-1)^2 * M.resources i < M.resources i - ∑ h, M.floor h i)
    (x y : N → ℝ) (c d ν ξ : H → N → ℝ)
    (hc : FiniteKKT M x c ν) (hd' : FiniteKKT M y d ξ)
    (hx : ∀ i, ∑ h, c h i = M.resources i)
    (hy : ∀ i, ∑ h, d h i = M.resources i) : x = y ∧ c = d ∧ ν = ξ := by
  have he := lemma3 M ⟨x,hc.1⟩ ⟨y,hd'.1⟩ q hq hσ (fun i => (hd i).le)
  simp only [Energy,demand_unique M ⟨x,hc.1⟩ c ν hc,demand_unique M ⟨y,hd'.1⟩ d ξ hd',
    hx,hy,sub_self,mul_zero,Finset.sum_const_zero] at he
  have hρ : ∀ i, 0 < loss q 0 (M.resources i) (∑ h, M.floor h i) :=
    fun i => by unfold loss; linarith only [hd i]
  have hp : x = y := by
    funext i
    have hi := (Finset.single_le_sum (fun j _ => mul_nonneg (hρ j).le
      (sq_nonneg (Real.sqrt (x j) - Real.sqrt (y j)))) (Finset.mem_univ i)).trans he
    have hz := le_antisymm hi (mul_nonneg (hρ i).le (sq_nonneg _))
    have hs := sub_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp hz).resolve_left (hρ i).ne'))
    exact (Real.sq_sqrt (hc.1 i).le).symm.trans
      ((congrArg (fun t : ℝ => t^2) hs).trans (Real.sq_sqrt (hd'.1 i).le))
  subst y
  have hh := finiteKKT_consumption_unique M _ _ _ _ _ hc hd'
  subst d
  exact ⟨rfl,rfl,(finiteKKT_nu_canonical M x c ν hc).trans
    (finiteKKT_nu_canonical M x c ξ hd').symm⟩

end MarkovEquilibrium.Revision.Boundary
