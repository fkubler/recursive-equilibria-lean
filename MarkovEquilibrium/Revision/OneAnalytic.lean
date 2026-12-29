import MarkovEquilibrium.TwoTheorem

/-! Appendix C.4. Analyticity and finiteness of the zero sets in (112). -/
noncomputable section
namespace MarkovEquilibrium.Revision.OneDirection
open TwoSharing Set Filter Real Classical
open scoped Topology
variable {S : Type*} (d : Economy S)

def shareChart (s : S) : PartialHomeomorph ℝ ℝ where
  toFun := d.κ s
  invFun := d.c₁ s
  source := Ioo 0 (d.E s)
  target := univ
  map_source' _ _ := mem_univ _
  map_target' k _ := d.mem s k
  left_inv' _ h := d.c_κ s h
  right_inv' k _ := d.κ_c s k
  open_source := isOpen_Ioo
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    exact ((continuousAt_const.mul (continuousAt_id.log hx.1.ne')).sub
      (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).log
        (sub_pos.mpr hx.2).ne'))).sub continuousAt_const
  continuousOn_invFun := (d.cont₁ s).continuousOn

theorem analytic_share (s : S) (k : ℝ) : AnalyticAt ℝ (d.c₁ s) k := by
  have X := d.pos₁ s k
  have Y := d.pos₂ s k
  have Y' := show 0 < d.E s - d.c₁ s k from Y
  have hκ : HasDerivAt (d.κ s) (d.γ₁*(1/d.c₁ s k) - d.γ₂*(-1/d.c₂ s k)) (d.c₁ s k) :=
    ((((hasDerivAt_id' _).log X.ne').const_mul _).sub
      ((((hasDerivAt_id' _).const_sub (d.E s)).log Y'.ne').const_mul _)).sub_const _
  have hq : d.γ₁*(1/d.c₁ s k) - d.γ₂*(-1/d.c₂ s k) = (d.D s k)⁻¹ := by
    rw [Economy.D, inv_div]
    field_simp
    ring
  rw [hq] at hκ
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (d.D s k)⁻¹
    (inv_ne_zero (d.D_pos s k).ne'))
  have ha : AnalyticAt ℝ (d.κ s) (d.c₁ s k) :=
    ((analyticAt_const.mul (analyticAt_id.log X)).sub
      (analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).log Y'))).sub analyticAt_const
  have he : fderiv ℝ (d.κ s) (d.c₁ s k) = e.toContinuousLinearMap := hκ.hasFDerivAt.fderiv
  exact (shareChart d s).analyticAt_symm (mem_univ k) ha he

theorem analytic_power {f : ℝ → ℝ} {k : ℝ} (h : AnalyticAt ℝ f k)
    (hp : ∀ k, 0 < f k) (a : ℝ) : AnalyticAt ℝ (fun x => f x ^ a) k := by
  simp_rw [Real.rpow_def_of_pos (hp _)]
  exact ((h.log (hp k)).mul analyticAt_const).rexp'

theorem analytic_flows (s : S) (k : ℝ) :
    AnalyticAt ℝ (d.g₁ s) k ∧ AnalyticAt ℝ (d.g₂ s) k := by
  have h₁ := analytic_share d s k
  have h₂ : AnalyticAt ℝ (d.c₂ s) k := analyticAt_const.sub h₁
  exact ⟨(analyticAt_const.mul (analytic_power h₁ (d.pos₁ s) _)).mul (h₁.sub analyticAt_const),
    (analyticAt_const.mul (analytic_power h₂ (d.pos₂ s) _)).mul (h₂.sub analyticAt_const)⟩

theorem finite_zeros {f : ℝ → ℝ} (ha : ∀ x, AnalyticAt ℝ f x) (hn : ∃ x, f x < 0)
    {K : Set ℝ} (hk : IsCompact K) : {x ∈ K | f x = 0}.Finite := by
  by_contra hi
  obtain ⟨x,_,hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi hk (fun _ h => h.1)
  have ha' : AnalyticOnNhd ℝ f univ := fun x _ => ha x
  have h : x ∈ closure ({z | f z = 0} \ {x}) := by
    rw [mem_closure_iff_frequently]
    exact (accPt_iff_frequently.mp hx).mono (fun y hy => ⟨hy.2.2,hy.1⟩)
  obtain ⟨y,hy⟩ := hn
  exact hy.ne (ha'.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ
    (mem_univ x) h (mem_univ y))


variable [Fintype S] (M : Model.Economy Bool S)
def avg (v : S → ℝ) (s : S) := M.beta * ∑ t, M.transition s t * v t

lemma avg_le (v : S → ℝ) {B : ℝ} (h : ∀ t, v t ≤ B) (s : S) : avg M v s ≤ M.beta * B := by
  apply mul_le_mul_of_nonneg_left _ M.beta_pos.le
  calc
    _ ≤ ∑ t, M.transition s t * B :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (M.transition_nonneg _ _)
    _ = B := by rw [← Finset.sum_mul,M.transition_sum,one_mul]

/-- None means that a transition keeps the ratio. Some fixes the wealth
at the next shock, either at zero or at a realized exit value. -/
def eval (p : S → Option ℝ) (v : S → ℝ) (s : S) := (p s).getD (v s)

variable (p : S → Option ℝ)
def B : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun v s := v s - avg M (fun t => if (p t).isSome then 0 else v t) s
  map_add' := by
    intro v w
    ext s
    have e : (fun t => if (p t).isSome then (0:ℝ) else (v+w) t) =
        fun t => (if (p t).isSome then 0 else v t) + (if (p t).isSome then 0 else w t) := by
      ext t
      split <;> simp
    rw [e]
    simp only [avg,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro c v
    ext s
    have e : (fun t => if (p t).isSome then (0:ℝ) else (c • v) t) =
        fun t => c * (if (p t).isSome then 0 else v t) := by
      ext t
      split <;> simp
    rw [e]
    simp only [avg,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub]
    congr 1
    rw [mul_left_comm c]
    apply congrArg (M.beta * ·)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _

theorem inject : Function.Injective (B M p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have nonpos (w : S → ℝ) (hw : B M p w = 0) (i : S) : w i ≤ 0 := by
    by_contra! hi
    obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ w ⟨i,Finset.mem_univ _⟩
    have hp := hi.trans_le (hs _ (Finset.mem_univ _))
    have e : w s - avg M (fun t => if (p t).isSome then 0 else w t) s = 0 := congrFun hw s
    have h := avg_le M (fun t => if (p t).isSome then 0 else w t)
      (B := w s) (by intro t; dsimp only; split; exact hp.le; exact hs t (Finset.mem_univ _)) s
    nlinarith only [h,e,mul_lt_mul_of_pos_right M.beta_lt_one hp]
  funext i
  have h₁ := nonpos v hv i
  have h₂ := nonpos (-v) (by rw [map_neg,hv,neg_zero]) i
  exact le_antisymm h₁ (neg_nonpos.mp h₂)

def inverse : (S → ℝ) ≃ₗ[ℝ] (S → ℝ) :=
  (LinearEquiv.ofBijective (B M p)
    ⟨inject M p,LinearMap.injective_iff_surjective.mp (inject M p)⟩).symm

def value (g : S → ℝ → ℝ) (k : ℝ) :=
  inverse M p (fun s => g s k + avg M (eval p 0) s)

theorem balance (g : S → ℝ → ℝ) (k : ℝ) (v : S → ℝ) :
    v = value M p g k ↔ ∀ s, v s = g s k + avg M (eval p v) s := by
  have he : B M p (value M p g k) = (fun s => g s k + avg M (eval p 0) s) := by
    exact (LinearEquiv.ofBijective (B M p)
      ⟨inject M p,LinearMap.injective_iff_surjective.mp (inject M p)⟩).apply_symm_apply _
  rw [← (inject M p).eq_iff,he,funext_iff]
  apply forall_congr'
  intro s
  have e : eval p v = fun t => eval p 0 t + (if (p t).isSome then 0 else v t) := by
    funext t
    cases h : p t <;> simp [eval,h]
  change v s - avg M (fun t => if (p t).isSome then 0 else v t) s = g s k + avg M (eval p 0) s ↔ _
  rw [e]
  simp only [avg,mul_add,Finset.sum_add_distrib]
  constructor <;> intro h <;> linarith

theorem equation_finite (g : S → ℝ → ℝ)
    (ha : ∀ s k, AnalyticAt ℝ (g s) k)
    (hcap : ∃ L : ℝ, ∀ s k, g s k ≤ (1-M.beta)*L)
    (hs : ∀ s B, ∃ k, g s k < B) (s : S) {K : Set ℝ} (hk : IsCompact K) :
    {k ∈ K | value M p g k s = 0}.Finite := by
  apply finite_zeros _ _ hk
  · intro k
    have h : AnalyticAt ℝ (fun x t => g t x + avg M (eval p 0) t) k :=
      AnalyticAt.pi (fun t => (ha t k).add analyticAt_const)
    let f : (S → ℝ) →L[ℝ] ℝ :=
      ((LinearMap.proj s).comp (inverse M p).toLinearMap).toContinuousLinearMap
    exact (f.analyticAt _).comp h
  · obtain ⟨L,hL⟩ := hcap
    obtain ⟨b,hb⟩ := (Set.finite_range (eval p 0)).bddAbove
    let U := max b L
    obtain ⟨k,hk'⟩ := hs s (-(M.beta*U))
    let v := value M p g k
    have e := (balance M p g k v).mp rfl
    have bound (a : ℝ) (hu : U ≤ a) (hv : ∀ j, v j ≤ a) : ∀ j, eval p v j ≤ a := by
      intro j
      have h : eval p 0 j ≤ b := hb (Set.mem_range_self _)
      cases h' : p j <;> simp [eval,h'] at h ⊢
      · exact hv j
      · exact h.trans ((le_max_left _ _).trans hu)
    have hv : ∀ j, v j ≤ U := by
      obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ v ⟨s,Finset.mem_univ _⟩
      suffices v t ≤ U from fun j => (ht j (Finset.mem_univ j)).trans this
      by_contra! h
      have hf := avg_le M _ (bound _ h.le (fun j => ht j (Finset.mem_univ _))) t
      have hl : L < v t := lt_of_le_of_lt (le_max_right _ _) h
      nlinarith only [e t,hf,hL t k,mul_pos (sub_pos.mpr M.beta_lt_one) (sub_pos.mpr hl)]
    refine ⟨k,?_⟩
    change v s < 0
    linarith only [e s,hk',avg_le M _ (bound _ le_rfl hv) s]

end MarkovEquilibrium.Revision.OneDirection
