import MarkovEquilibrium.BranchGenericCompact
import MarkovEquilibrium.BranchGenericSmooth
import MarkovEquilibrium.BranchGenericIFT

/-!
# Generic local branch graph under (N)

This version applies beyond the calibration. Only the single strict binding
floor and the regular unique reference clearing are needed. The tree can
be any rooted tree on the three nodes and the exponents can differ.
-/

noncomputable section
namespace MarkovEquilibrium.Branch
open Model FinitePrimitives Filter Topology
set_option maxHeartbeats 1000000

namespace Generic
variable (M : FiniteEconomy I I)

theorem branch_map (w : Triple) (c ν : Plan) (hn : BranchCondition M w c ν) :
    ∃ σ : Triple → BranchResult, ContDiffAt ℝ 1 σ 1 ∧ σ 1 = ((expPrice w).val,c) ∧
      ∀ᶠ x in 𝓝 (1:Triple), ∀ b : BranchResult,
        IsFiniteClearing (withMu M (marginal M x)) b.1 b.2 ↔ b = σ x := by
  have hr : jacDet (fun v => F M (1,v)) w ≠ 0 := by
    rw [show (fun v => F M (1,v)) = logResidual M from funext (F_ref M)]
    exact hn.regular
  obtain ⟨f,hf,he,hinv⟩ := implicit_price (F M) w (smooth_F M hn) (F_ref_zero M hn) hr
  let σ : Triple → BranchResult := fun x => ((expPrice (f x)).val,Dmd M (x,f x))
  have hs : ContDiffAt ℝ 1 σ 1 := by
    apply ContDiffAt.prodMk
    · exact contDiffAt_pi.mpr fun v => (contDiffAt_pi.mp hf v).exp
    · have hd : ContDiffAt ℝ 1 (Dmd M) (1,f 1) := by rw [he]; exact smooth_dmd M hn
      exact hd.comp (f := fun x => (x,f x)) 1 (contDiffAt_id.prodMk hf)
  refine ⟨σ,hs,?_,?_⟩
  · simp only [σ,he,Dmd_ref M hn]
  filter_upwards [uniforms_near M hn hinv] with x hx
  let Mx := withMu M (marginal M x)
  have hone (p : Triple) (d : Plan) (hc : IsFiniteClearing Mx p d) : (p,d) = σ x := by
    let u := fun n => Real.log (p n)
    have hp : (expPrice u).val = p := funext fun n => Real.exp_log (hc.1 n)
    have hd : Dmd M (x,u) = d := by
      funext h
      apply Eq.symm
      apply (((finite_demand_from_primitives Mx).2 (expPrice u)).2.2.1 h _).mp
      rw [hp]
      exact hc.2.1 h
    have hz : F M (x,u) = 0 := by
      funext t
      simp only [F,hd]
      exact sub_eq_zero.mpr (hc.2.2 t).symm
    have hf' : u = f x := hx u hz hz
    unfold σ
    rw [← hf',hp,hd]
  intro b
  refine ⟨fun h => hone _ _ h,fun h => ?_⟩
  obtain ⟨p,d,hd⟩ := finite_clearing_exists Mx
  rw [h, ← hone p d hd]
  exact hd

end Generic

theorem generic_local_branch (M : FiniteEconomy I I) (_htree : M.tree = chain)
    (w : Triple) (c ν : Plan) (hn : BranchCondition M w c ν) :
    ∃ σ : Triple → BranchResult, ContDiffAt ℝ 1 σ 1 ∧
      ∀ᶠ x in 𝓝 (1:Triple), ∀ b : BranchResult,
        (∃ hx : ∀ h, 0 < x h, IsFiniteClearing
          { M with
            mu := fun h => M.mu h / (x h)^3,
            mu_pos := fun h => div_pos (M.mu_pos h) (pow_pos (hx h) _) } b.1 b.2) ↔ b = σ x := by
  obtain ⟨σ,hs,_,hg⟩ := Generic.branch_map M w c ν hn
  have hnear : ∀ᶠ x in 𝓝 (1:Triple), ∀ h, (1/2:ℝ) < x h :=
    eventually_all.mpr fun h =>
      (continuous_apply h).continuousAt.eventually (lt_mem_nhds (by norm_num))
  refine ⟨σ,hs,?_⟩
  filter_upwards [hnear,hg] with x hx hg b
  have hp (h : I) : 0 < x h := lt_trans (by norm_num) (hx h)
  have he : withMu M (Generic.marginal M x) =
      { M with
            mu := fun h => M.mu h / (x h)^3,
            mu_pos := fun h => div_pos (M.mu_pos h) (pow_pos (hp h) _) } := by
    have hm (h : I) : max (1/2:ℝ) (x h) = x h := max_eq_right (hx h).le
    simp only [withMu, Generic.marginal,hm]
  rw [← hg b,he]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨hp,h⟩⟩

end MarkovEquilibrium.Branch
