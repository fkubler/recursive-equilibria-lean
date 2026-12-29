import MarkovEquilibrium.Revision.Poisson
import MarkovEquilibrium.Revision.Common

/-!
Theorem 5(d). The argument is uniform in the initial shock, discount
factor above the threshold, and ownership of the pledgeable income.
-/
noncomputable section
namespace MarkovEquilibrium.Revision.Patient
open Sweep TwoAcyclic TwoPath Model Set Classical Filter
open scoped Topology
variable {S J : Type*} [Fintype S]

/-- Bracket the ratio by the last zero of the first average preceding
the first zero of the second average. -/
theorem bracket (f g : ℝ → ℝ) (cf : Continuous f) (cg : Continuous g)
    (sep : ∀ k, f k ≤ 0 → 0 < g k)
    {l r : ℝ} (lr : l ≤ r) (hl : f l < 0) (hr : g r < 0) :
    ∃ u m v, u < m ∧ m < v ∧ f u = 0 ∧ g v = 0 ∧
      (∀ k ∈ Icc u m, 0 < g k) ∧ (∀ k ∈ Icc m v, 0 < f k) := by
  obtain ⟨y,hy,hy0⟩ := intermediate_value_Icc' lr cg.continuousOn
    (show (0:ℝ) ∈ Icc (g r) (g l) from ⟨hr.le,(sep l hl.le).le⟩)
  have hc : IsCompact (Icc l r ∩ g ⁻¹' {0}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage cg)
  obtain ⟨v,⟨hv,hv0⟩,hmin⟩ := hc.exists_isLeast ⟨y,hy,hy0⟩
  change g v = 0 at hv0
  have hvp : 0 < f v := lt_of_not_ge fun h => (sep v h).ne' hv0
  obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc hv.1 cf.continuousOn
    (show (0:ℝ) ∈ Icc (f l) (f v) from ⟨hl.le,hvp.le⟩)
  have hc' : IsCompact (Icc l v ∩ f ⁻¹' {0}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage cf)
  obtain ⟨u,⟨hu,hu0⟩,hmax⟩ := hc'.exists_isGreatest ⟨z,hz,hz0⟩
  change f u = 0 at hu0
  have uv : u < v := lt_of_le_of_ne hu.2 (fun h => hvp.ne' (h ▸ hu0))
  obtain ⟨m,um,mv⟩ := exists_between uv
  refine ⟨u,m,v,um,mv,hu0,hv0,?_,?_⟩
  · intro k hk
    by_contra! hn
    obtain ⟨t,ht,ht0⟩ := intermediate_value_Icc' (hu.1.trans hk.1) cg.continuousOn
      (show (0:ℝ) ∈ Icc (g k) (g l) from ⟨hn,(sep l hl.le).le⟩)
    exact (not_le.mpr (ht.2.trans_lt (hk.2.trans_lt mv)))
      (hmin ⟨⟨ht.1,ht.2.trans (hk.2.trans (mv.le.trans hv.2))⟩,ht0⟩)
  · intro k hk
    by_contra! hn
    obtain ⟨t,ht,ht0⟩ := intermediate_value_Icc hk.2 cf.continuousOn
      (show (0:ℝ) ∈ Icc (f k) (f v) from ⟨hn,hvp.le⟩)
    exact (not_le.mpr (um.trans_le (hk.1.trans ht.1)))
      (hmax ⟨⟨hu.1.trans (um.le.trans (hk.1.trans ht.1)),ht.2⟩,ht0⟩)

namespace Chain
variable (p : Chain S)

def mean (g : S → ℝ → ℝ) (k : ℝ) := p.avg (fun s => g s k)

lemma mean_cont (g : S → ℝ → ℝ) (cg : ∀ s, Continuous (g s)) : Continuous (p.mean g) :=
  p.avg.continuous_of_finiteDimensional.comp (continuous_pi cg)

theorem ratio (d : TwoSharing.Economy S) :
    ∃ u m v, u < m ∧ m < v ∧ p.mean d.g₁ u = 0 ∧ p.mean d.g₂ v = 0 ∧
      (∀ k ∈ Icc u m, 0 < p.mean d.g₂ k) ∧ (∀ k ∈ Icc m v, 0 < p.mean d.g₁ k) := by
  letI : Nonempty S := ⟨p.anchor⟩
  obtain ⟨⟨l,hl,neg⟩,⟨r,hr,neg'⟩⟩ := short d 0
  apply bracket _ _ (p.mean_cont _ d.cont_g₁) (p.mean_cont _ d.cont_g₂) _ (hl.trans hr)
    (p.negative neg) (p.negative neg')
  intro k h
  let x := fun s => d.g₁ s k
  let y := fun s => d.g₂ s k
  have hh : 0 < p.avg (x + Real.exp (-k) • y) := by
    apply p.positive
    intro s
    change 0 < d.g₁ s k + Real.exp (-k) * d.g₂ s k
    rw [TwoSharing.Economy.g₁,TwoSharing.Economy.g₂,← mul_assoc,← d.m_ratio,← mul_add]
    exact mul_pos (d.mu₁ _ _) (by linarith [d.clear s k,d.slack s])
  rw [map_add,map_smul,smul_eq_mul] at hh
  change p.avg x ≤ 0 at h
  exact pos_of_mul_pos_right (show 0 < Real.exp (-k) * p.avg y by linarith) (Real.exp_pos _).le

/-- A fixed ratio whose mean flow is zero cannot have everywhere
nonnegative wealth unless every flow is zero. -/
theorem exclude (q : Kernel S) (hp : q.P = p.P) (x v : S → ℝ)
    (zero : p.avg x = 0) (hv : ∀ s, v s = x s + q.Q s v)
    (nn : ∀ s, 0 ≤ v s) : ∀ s, x s = 0 := by
  have e : v = x + q.β • p.E v := by
    ext s
    rw [hv s, Kernel.Q,hp]
    rfl
  have he := congrArg p.avg e
  rw [map_add,zero,zero_add,map_smul,smul_eq_mul,p.stationary] at he
  have z : v = 0 := by
    ext i
    by_contra h
    have ep := p.strict nn (lt_of_le_of_ne (nn i) (Ne.symm h))
    exact (mul_lt_of_lt_one_left ep q.lt).ne he.symm
  rw [z,map_zero,smul_zero,add_zero] at e
  exact fun s => congrFun e.symm s

end Chain

theorem flow_lower {θ γ e x y : ℝ} (ht : 0 < θ) (hg : 0 < γ) (he : 0 < e)
    (hx : 0 < x) (hxy : x ≤ y) :
    θ * x^(-γ) * (-e) ≤ θ * y^(-γ) * (y-e) := by
  have hy := hx.trans_le hxy
  calc
    _ ≤ θ * y^(-γ) * (-e) := mul_le_mul_of_nonpos_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy (neg_nonpos.mpr hg.le))
        ht.le) (neg_nonpos.mpr he.le)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (mul_pos ht (Real.rpow_pos_of_pos hy _)).le

theorem bounded [Nonempty S] (d : TwoSharing.Economy S) (m : ℝ) :
    ∃ c, (∀ s k, m ≤ k → c ≤ d.g₁ s k) ∧ (∀ s k, k ≤ m → c ≤ d.g₂ s k) := by
  let b := fun s => min (d.m₁ s m * (-d.e₁ s)) (d.m₂ s m * (-d.e₂ s))
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ b Finset.univ_nonempty
  refine ⟨b i, ?_,?_⟩
  · intro s k h
    exact ((hi _ (Finset.mem_univ s)).trans (min_le_left _ _)).trans
      (flow_lower (d.ht₁ s) d.hg₁ (d.he₁ s) (d.pos₁ s m) ((d.strict_c s).monotone h))
  · intro s k h
    exact ((hi _ (Finset.mem_univ s)).trans (min_le_right _ _)).trans
      (flow_lower (d.ht₂ s) d.hg₂ (d.he₂ s) (d.pos₂ s m)
        (sub_le_sub_left ((d.strict_c s).monotone h) _))

namespace Chain
variable (p : Chain S) (q : Kernel S)

def High (g : S → ℝ → ℝ) (C : Set ℝ) (B : ℝ) : Prop :=
  ∀ k ∈ C, ∀ v : S → ℝ, (∀ s, v s = g s k + q.Q s v) → ∀ s, B ≤ v s

def Barrier (c B : ℝ) : Prop :=
  ∀ j : S, ∃ w : S → ℝ, (∀ s, 0 ≤ w s) ∧ w j ≤ B ∧ ∀ s, s ≠ j → w s ≤ c + q.β * p.E w s

theorem start {g : S → ℝ → ℝ} (cg : ∀ s, Continuous (g s))
    {C : Set ℝ} {m B : ℝ} (hm : m ∈ C) (nn : 0 ≤ B) (high : High q g C B) :
    Starts q g m := by
  obtain ⟨Y,_,hy⟩ := q.value g (fun _ _ => m) cg (fun _ => continuous_const)
    (l := m) (u := m) (fun _ _ => ⟨le_rfl,le_rfl⟩)
  exact ⟨fun s => Y s m,fun s => hy s m,fun s =>
    nn.trans (high m hm (fun i => Y i m) (fun i => hy i m) s)⟩

/-- Once j occurs, all shocks keep the new ratio. Before then the
surplus is bounded below on the invariant half-line D. -/
theorem safe (hp : q.P = p.P) {a b : S → ℝ} (ab : ∀ s, a s ≤ b s)
    (g V : S → ℝ → ℝ) (hv : Recurs q a b g V)
    (D C : Set ℝ) (maps : ∀ s, MapsTo (L a b s) D D)
    {c B : ℝ} (low : ∀ s, ∀ k ∈ D, c ≤ g s k) (bar : p.Barrier q c B)
    (high : High q g C B) (j : S)
    (enter : ∀ k ∈ D, L a b j k ∈ C)
    (fix : ∀ k ∈ D, ∀ s, L a b s (L a b j k) = L a b j k) :
    ∀ s, ∀ k ∈ D, 0 ≤ V s k := by
  apply p.propagate q hp _ V D maps (reach a b ab)
    (fun s k hk => (add_le_add (low s _ (maps s hk)) le_rfl).trans_eq (hv s k).symm)
    j _ (bar j)
  intro k hk
  have he (s : S) : V s (L a b j k) =
      g s (L a b j k) + q.Q s (fun t => V t (L a b j k)) := by
    rw [hv s (L a b j k),fix k hk]
  exact (high _ (enter k hk) _ he j).trans_eq ((he j).trans (hv j k).symm)

end Chain

def HasCommon (d : TwoSharing.Economy S) : Prop :=
  ∃ B : S → Band, (∀ s, d.data.Solves s B) ∧ ∃ k, ∀ s, k ∈ Icc (B s).a (B s).b

theorem assemble (p : Chain S) (d : TwoSharing.Economy S)
    (row : ∀ s, ∑ t, d.P s t = 1) (hp : d.P = p.P)
    {u m v c B : ℝ} (um : u ≤ m) (mv : m ≤ v) (nn : 0 ≤ B)
    (hu : p.mean d.g₁ u = 0) (hv : p.mean d.g₂ v = 0)
    (c₁ : ∀ s k, m ≤ k → c ≤ d.g₁ s k) (c₂ : ∀ s k, k ≤ m → c ≤ d.g₂ s k)
    (bar : p.Barrier (kernel d row) c B)
    (h₁ : Chain.High (kernel d row) d.g₁ (Icc m v) B)
    (h₂ : Chain.High (kernel d row) d.g₂ (Icc u m) B) :
    HasCommon d := by
  letI : Nonempty S := ⟨p.anchor⟩
  let q := kernel d row
  by_cases hr : ∃ k, ∀ s, d.e₁ s ≤ d.c₁ s k ∧ d.e₂ s ≤ d.c₂ s k
  · obtain ⟨k,hk⟩ := hr
    obtain ⟨R,sol,common⟩ := static_bands d row hk
    exact ⟨R,sol,k,common⟩
  obtain ⟨a,b,X,Y,ha,hb,hx,hy,px,py,zx,zy⟩ := both d row (u := m)
    (Chain.start q (C := Icc m v) d.cont_g₁ ⟨le_rfl,mv⟩ nn h₁) (Chain.start q (C := Icc u m) d.cont_g₂ ⟨um,le_rfl⟩ nn h₂)
  have ab (s : S) := (ha s).trans (hb s)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ b Finset.univ_nonempty
  have ua : u ≤ a i := by
    apply le_of_not_gt
    intro h
    have hold (s : S) : L a b s u = u :=
      clamp_fixed ⟨(hi s (Finset.mem_univ _)).trans h.le,um.trans (hb s)⟩
    have recU (s : S) : X s u = d.g₁ s u + q.Q s (fun t => X t u) := by rw [hx s u,hold]
    have z := p.exclude q hp _ _ hu recU (fun s => px s u um)
    apply hr
    refine ⟨u, ?_⟩
    intro s
    have e : d.c₁ s u = d.e₁ s :=
      sub_eq_zero.mp ((mul_eq_zero.mp (z s)).resolve_left (d.mu₁ _ _).ne')
    exact ⟨e.ge,by linarith [d.clear s u,d.slack s]⟩
  have bv : b j ≤ v := by
    apply le_of_not_gt
    intro h
    have hold (s : S) : L a b s v = v :=
      clamp_fixed ⟨(ha s).trans mv,h.le.trans (hj s (Finset.mem_univ _))⟩
    have recV (s : S) : Y s v = d.g₂ s v + q.Q s (fun t => Y t v) := by rw [hy s v,hold]
    have z := p.exclude q hp _ _ hv recV (fun s => py s v mv)
    apply hr
    refine ⟨v, ?_⟩
    intro s
    have e : d.c₂ s v = d.e₂ s :=
      sub_eq_zero.mp ((mul_eq_zero.mp (z s)).resolve_left (d.mu₂ _ _).ne')
    exact ⟨by linarith [d.clear s v,d.slack s],e.ge⟩
  have up : ∀ s, MapsTo (L a b s) (Ici m) (Ici m) :=
    fun s _ hk => le_max_of_le_right (le_min (hb s) hk)
  have down : ∀ s, MapsTo (L a b s) (Iic m) (Iic m) :=
    fun s _ hk => max_le (ha s) ((min_le_right _ _).trans hk)
  have allX (s : S) (k : ℝ) : 0 ≤ X s k := by
    rcases le_total k m with h | h
    · exact px s k h
    refine p.safe q hp ab d.g₁ X hx (Ici m) _ up c₁ bar h₁ j ?_ ?_ s k h
    · intro x he
      exact ⟨up j he,(clamp_mem (ab j) x).2.trans bv⟩
    · intro x he t
      exact clamp_fixed ⟨(ha t).trans (up j he),(clamp_mem (ab j) x).2.trans (hj t (Finset.mem_univ _))⟩
  have allY (s : S) (k : ℝ) : 0 ≤ Y s k := by
    rcases le_total m k with h | h
    · exact py s k h
    refine p.safe q hp ab d.g₂ Y hy (Iic m) _ down c₂ bar h₂ i ?_ ?_ s k h
    · intro x he
      exact ⟨ua.trans (clamp_mem (ab i) x).1,down i he⟩
    · intro x he t
      exact clamp_fixed ⟨(hi t (Finset.mem_univ _)).trans (clamp_mem (ab i) x).1,(down i he).trans (hb t)⟩
  obtain ⟨R,sol,ea,eb⟩ := bands d row a b ab X Y hx hy allX allY zx zy
  exact ⟨R,sol,m,fun s => by rw [ea,eb]; exact ⟨ha s,hb s⟩⟩

theorem patient (p : Chain S) (d : TwoSharing.Economy S) :
    ∀ᶠ β : ℝ in 𝓝 1, ∀ d' : TwoSharing.Economy S,
      d'.P = p.P → (∀ s, ∑ t, d'.P s t = 1) → d'.β = β →
      d'.g₁ = d.g₁ → d'.g₂ = d.g₂ → HasCommon d' := by
  letI : Nonempty S := ⟨p.anchor⟩
  obtain ⟨u,m,v,um,mv,hu,hv,h₂,h₁⟩ := p.ratio d
  obtain ⟨c,c₁,c₂⟩ := bounded d m
  obtain ⟨B,nn,hb⟩ := p.barriers c
  have l₁ := p.large isCompact_Icc d.g₁ d.cont_g₁ h₁ B
  have l₂ := p.large isCompact_Icc d.g₂ d.cont_g₂ h₂ B
  filter_upwards [hb,l₁,l₂] with β bar x y d' hp row eq e₁ e₂
  refine assemble p d' row hp um.le mv.le nn (c := c) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e₁]; exact hu
  · rw [e₂]; exact hv
  · rw [e₁]; exact c₁
  · rw [e₂]; exact c₂
  · subst β; exact bar
  · rw [e₁]; exact x (kernel d' row) eq hp
  · rw [e₂]; exact y (kernel d' row) eq hp

end Patient
open Model TwoPath
variable {S J : Type*} [Fintype S]
open Set

open Patient in
/-- Theorem 5(d). The threshold works simultaneously for every economy
with the given transition matrix and the two given surplus functions.
These do not involve beta or individual pledgeable endowments. -/
theorem theorem5d [Nonempty S] [Countable J] [TopologicalSpace S] [DiscreteTopology S]
    (M : Economy Bool S) (irr : Communicates M.transition) :
    ∃ β₀ : ℝ, β₀ < 1 ∧ ∀ N : Economy Bool S, N.transition = M.transition →
      (econ N).g₁ = (econ M).g₁ → (econ N).g₂ = (econ M).g₂ → β₀ ≤ N.beta →
      ∀ T : EventTree N J, FiniteMarkov N T (Fintype.card S) := by
  let p : Chain S := ⟨Classical.arbitrary S,M.transition,M.transition_nonneg,M.transition_sum,irr⟩
  have h := patient p (econ M)
  obtain ⟨β₀,hb,hsub⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := Iio (1 : ℝ))) h)
  refine ⟨β₀,hb,?_⟩
  intro N hp e₁ e₂ hn T
  obtain ⟨B,sol,common⟩ := hsub (show N.beta ∈ Ico β₀ 1 from ⟨hn,N.beta_lt_one⟩)
    (econ N) hp N.transition_sum rfl e₁ e₂
  exact finite_of_common N T B sol common

end MarkovEquilibrium.Revision
