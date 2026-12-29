import MarkovEquilibrium.BranchNearby
import MarkovEquilibrium.DemandDegree
import MarkovEquilibrium.PaperFixedPoint

/-!
# Lemma 8 under condition (N), without calibrating the branch data
-/

noncomputable section
namespace MarkovEquilibrium.Branch
open Model FinitePrimitives Filter Topology

structure BranchCondition (M : FiniteEconomy I I) (w : Triple) (c ν : Plan) : Prop where
  clears : IsFiniteClearing M (expPrice w).val c
  unique : ∀ p d, IsFiniteClearing M p d → p = (expPrice w).val ∧ d = c
  multipliers : FiniteKKT M (expPrice w).val c ν
  B_strict : 0 < ν 1 1
  elsewhere_slack : ∀ h t, (h,t) ≠ ((1:I),(1:I)) →
    0 < finiteWealth M h (expPrice w).val (c h) t
  regular : jacDet (logResidual M) w ≠ 0

namespace Generic
variable (M : FiniteEconomy I I)

def marginal (x : Triple) : PriceDomain I :=
  ⟨fun h => M.mu h / max (1/2) (x h) ^ 3, fun h => div_pos (M.mu_pos h)
    (pow_pos (lt_max_of_lt_left (by norm_num)) _)⟩

theorem marginal_ref : (marginal M 1).val = M.mu := by
  funext h
  simp only [marginal, Pi.one_apply, max_eq_right (by norm_num : (1/2 : ℝ) ≤ 1), one_pow, div_one]

theorem map_ref : withMu M (marginal M 1) = M := by
  unfold withMu
  simp only [marginal_ref]

theorem marginal_cont : Continuous (marginal M) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro h
  exact continuous_const.div ((continuous_const.max (continuous_apply h)).pow 3)
    (fun x => (pow_pos (lt_max_of_lt_left (by norm_num : (0:ℝ) < 1/2)) 3).ne')

theorem marginal_smooth (h : I) :
    ContDiffAt ℝ 1 (fun x => (marginal M x).val h) 1 := by
  have he : ∀ᶠ x in 𝓝 (1:Triple), (1/2:ℝ) < x h :=
    (continuous_apply h).continuousAt.eventually (lt_mem_nhds (by norm_num))
  have hd : ContDiffAt ℝ 1 (fun x : Triple => x h) 1 := contDiffAt_pi.mp contDiffAt_id h
  have hs : ContDiffAt ℝ 1 (fun x : Triple => M.mu h / (x h)^3) 1 :=
    contDiffAt_const.div (hd.pow 3) (by simp)
  exact hs.congr_of_eventuallyEq (he.mono fun x hx => by simp only [marginal,max_eq_right hx.le])

def Dmd (z : Triple × Triple) : Plan :=
  demand (withMu M (marginal M z.1)) (expPrice z.2)

def F (z : Triple × Triple) : Triple := fun v => M.resources v - ∑ h, Dmd M z h v

theorem F_ref (w : Triple) : F M (1,w) = logResidual M w := by
  funext v
  simp only [F,Dmd,map_ref,logResidual]

theorem exp_cont : Continuous (expPrice (N := I)) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun n => Real.continuous_exp.comp (continuous_apply n)

theorem dmd_cont : Continuous (Dmd M) :=
  (demand_joint_continuous M).comp (((marginal_cont M).comp continuous_fst).prodMk
    (exp_cont.comp continuous_snd))

theorem F_cont : Continuous (F M) := by
  apply continuous_pi
  intro t
  exact continuous_const.sub (continuous_finset_sum _ fun h _ =>
    (continuous_apply t).comp ((continuous_apply h).comp (dmd_cont M)))

theorem KKT (z : Triple × Triple) :
    FiniteKKT (withMu M (marginal M z.1)) (expPrice z.2).val (Dmd M z)
      (canonicalNu (withMu M (marginal M z.1)) (expPrice z.2).val (Dmd M z)) := by
  obtain ⟨ν,hk⟩ := demand_has_kkt (withMu M (marginal M z.1)) (expPrice z.2)
  unfold Dmd
  rw [← finiteKKT_nu_canonical _ _ _ _ hk]
  exact hk

theorem F_clear (x u : Triple) (h : F M (x,u) = 0) :
    IsFiniteClearing (withMu M (marginal M x)) (expPrice u).val (Dmd M (x,u)) := by
  refine ⟨(expPrice u).property,demand_optimal _ _,?_⟩
  exact fun n => (sub_eq_zero.mp (congrFun h n : F M (x,u) n = 0)).symm

theorem F_ref_zero {w : Triple} {c ν : Plan} (hn : BranchCondition M w c ν) :
    F M (1,w) = 0 := by
  rw [F_ref]
  exact (logResidual_zero_iff M w).mpr ⟨_,hn.clears⟩

theorem Dmd_ref {w : Triple} {c ν : Plan} (hn : BranchCondition M w c ν) : Dmd M (1,w) = c := by
  have ht := F_clear M _ _ (F_ref_zero M hn)
  rw [map_ref] at ht
  exact (hn.unique _ _ ht).2

end Generic
end MarkovEquilibrium.Branch
