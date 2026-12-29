import MarkovEquilibrium.DemandDegree
import MarkovEquilibrium.PaperFixedPoint

/-! A direct orientation theorem for the monotone regime.
This proof uses the global estimate in Lemma 3, without degree theory.
Differentiability at the clearing point suffices. -/
open Filter Set Topology
noncomputable section
namespace MarkovEquilibrium.FinitePrimitives
open Model
variable {N H : Type*} [Fintype N] [Fintype H]

/-- If every nonzero vector has some coordinate with a strictly
positive own product, the linear map has positive determinant. -/
theorem positive_det_of_sign (A : (N → ℝ) →L[ℝ] (N → ℝ))
    (ha : ∀ v, v ≠ 0 → ∃ n, 0 < v n * A v n) : 0 < A.det := by
  let B := fun t : ℝ => (1-t) • ContinuousLinearMap.id ℝ (N → ℝ) + t • A
  have hc : Continuous B := by unfold B; fun_prop
  have hdet : Continuous fun t => (B t).det := ContinuousLinearMap.continuous_det.comp hc
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (B t).det ≠ 0 := by
    have hi : Function.Injective (B t).toLinearMap := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      by_contra hn
      obtain ⟨i,hp⟩ := ha v hn
      have he : (1-t)*v i + t * A v i = 0 := congrFun hv i
      rcases ht.1.eq_or_lt with hz|hz
      · rw [← hz] at he
        simp at he
        simp [he] at hp
      · nlinarith only [mul_pos hz hp,mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg (v i)),
          congrArg (fun x : ℝ => v i * x) he]
    exact (LinearEquiv.ofBijective (B t).toLinearMap
      ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).isUnit_det'.ne_zero
  have h0 : (B 0).det = 1 := by
    simp only [B,sub_zero,one_smul,zero_smul,add_zero]
    exact LinearMap.det_id
  have h1 : B 1 = A := by simp [B]
  by_contra! h
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hdet.continuousOn
    (show (0:ℝ) ∈ Icc (B 1).det (B 0).det by rw [h0,h1]; exact ⟨h,zero_le_one⟩)
  exact he t ht heq

private def rootPrice (y : N → ℝ) : PriceDomain N :=
  ⟨fun i => Real.exp (y i/2),fun _ => Real.exp_pos _⟩

private lemma root_square (y : N → ℝ) : squarePrice (rootPrice y) = expPrice y := by
  ext n
  change (Real.exp (y n/2))^2 = Real.exp (y n)
  rw [Real.exp_half,Real.sq_sqrt (Real.exp_pos _).le]

private lemma root_residual (M : FiniteEconomy H N) (y : N → ℝ) (i : N) :
    aggregateResidual M (demand M) (rootPrice y) i =
    Real.exp (y i/2) * logResidual M y i := by
  rw [aggregateResidual,root_square]
  rfl

theorem jacobian_sign (M : FiniteEconomy H N) (hg : ∀ h, M.gamma h ≤ 2)
    (y : N → ℝ) (hy : logResidual M y = 0)
    (hd : DifferentiableAt ℝ (logResidual M) y) (v : N → ℝ) (hv : v ≠ 0) :
    ∃ i, 0 < v i * (fderiv ℝ (logResidual M) y v) i := by
  let A := fderiv ℝ (logResidual M) y
  let z := fun t : ℝ => y + t • v
  let x := fun t => (rootPrice (z t)).val
  let r := fun t => aggregateResidual M (demand M) (rootPrice (z t))
  let d := fun i => M.resources i - ∑ h, M.floor h i
  let u := fun i => Real.exp (y i/2) * (v i/2)
  have dz : HasDerivAt z v 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa only [z,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] using
      (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (y i))
  have hz : z 0 = y := by simp [z]
  have dx (i : N) : HasDerivAt (fun t => x t i) (u i) 0 := by
    have hp := ((hasDerivAt_pi.mp dz i).div_const 2).exp
    rw [hz] at hp
    exact hp
  have df : HasDerivAt (logResidual M ∘ z) (A v) 0 := by
    have hh : HasFDerivAt (logResidual M) A (z 0) := by rw [hz]; exact hd.hasFDerivAt
    exact hh.comp_hasDerivAt 0 dz
  have dr (i : N) : HasDerivAt (fun t => r t i) (Real.exp (y i/2) * A v i) 0 := by
    have hh := (dx i).mul (hasDerivAt_pi.mp df i)
    simp only [Function.comp_apply,hz,hy,Pi.zero_apply,mul_zero,zero_add] at hh
    simp only [r,root_residual]
    simpa only [x,rootPrice,hz,mul_comm] using hh
  let X := fun (t : ℝ) i => t⁻¹ * (x t i - x 0 i)
  let R := fun (t : ℝ) i => t⁻¹ * (r t i - r 0 i)
  have hx (i : N) : Tendsto (fun t => X t i) (𝓝[>] 0) (𝓝 (u i)) := by
    simpa only [X,zero_add,smul_eq_mul] using (dx i).tendsto_slope_zero_right
  have hr (i : N) : Tendsto (fun t => R t i) (𝓝[>] 0) (𝓝 (Real.exp (y i/2) * A v i)) := by
    simpa only [R,zero_add,smul_eq_mul] using (dr i).tendsto_slope_zero_right
  have hq : (∑ i, d i * (u i)^2) ≤ ∑ i, u i * (Real.exp (y i/2) * A v i) := by
    apply le_of_tendsto_of_tendsto
      (tendsto_finset_sum _ (fun i _ => (tendsto_const_nhds (x := d i)).mul ((hx i).pow 2)))
      (tendsto_finset_sum _ (fun i _ => (hx i).mul (hr i)))
    apply Eventually.of_forall
    intro t
    have hl : (∑ i, d i * (x t i - x 0 i)^2) ≤ ∑ i, (x t i - x 0 i) * (r t i - r 0 i) :=
      finite_aggregate_energy_from_primitives M hg (rootPrice (z t)) (rootPrice (z 0))
    have hh := mul_le_mul_of_nonneg_left hl (sq_nonneg t⁻¹)
    rw [Finset.mul_sum,Finset.mul_sum] at hh
    simp only [X,R]
    convert hh using 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  have hp : 0 < ∑ i, d i * (u i)^2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    have hu : u i ≠ 0 := mul_ne_zero (Real.exp_pos _).ne'
      (div_ne_zero hi (by norm_num : (2:ℝ) ≠ 0))
    exact Finset.sum_pos' (fun j _ => mul_nonneg (M.slack_pos j).le (sq_nonneg _))
      ⟨i,Finset.mem_univ _,mul_pos (M.slack_pos _) (sq_pos_of_ne_zero hu)⟩
  by_contra! hn
  apply (not_le_of_gt (hp.trans_le hq))
  apply Finset.sum_nonpos
  intro i _
  have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (Real.exp (y i/2))) (hn i)
  unfold u A
  linarith only [hh]

theorem jacDet_pos_of_monotone (M : FiniteEconomy H N) (hg : ∀ h, M.gamma h ≤ 2)
    (y : N → ℝ) (hy : logResidual M y = 0)
    (hd : DifferentiableAt ℝ (logResidual M) y) :
    0 < jacDet (logResidual M) y :=
  positive_det_of_sign _ (jacobian_sign M hg y hy hd)

/-- For γ ≤ 2 the complete regular index sum requires no degree hypotheses.
At a differentiable zero, regularity itself follows from the energy inequality. -/
theorem index_sum_of_monotone (M : FiniteEconomy H N) (hg : ∀ h, M.gamma h ≤ 2)
    (hd : ∀ y, logResidual M y = 0 → DifferentiableAt ℝ (logResidual M) y) :
    ∃ s : Finset (N → ℝ), (∀ y, y ∈ s ↔ logResidual M y = 0) ∧
      (∑ y ∈ s, if 0 < jacDet (logResidual M) y then (1:ℤ) else -1) = 1 := by
  classical
  obtain ⟨p,c,hc⟩ := finite_clearing_exists M
  let y := fun i => Real.log (p i)
  have he : (expPrice y).val = p := funext (fun i => Real.exp_log (hc.1 i))
  have hy : logResidual M y = 0 := (logResidual_zero_iff M y).mpr (by rw [he]; exact ⟨c,hc⟩)
  refine ⟨{y},fun x => ?_,by simp [jacDet_pos_of_monotone M hg y hy (hd y hy)]⟩
  rw [Finset.mem_singleton]
  refine ⟨fun h => h.symm ▸ hy,fun h => ?_⟩
  obtain ⟨d,hx⟩ := (logResidual_zero_iff M x).mp h
  have eq := (finite_clearing_unique_from_primitives M hg _ _ _ _ hx hc).1
  exact funext fun i => Real.exp_injective (congrFun (eq.trans he.symm) i)
end MarkovEquilibrium.FinitePrimitives
