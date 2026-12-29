import MarkovEquilibrium.BranchGeneral

/-! # The demand formula selected by strict complementarity -/

noncomputable section
namespace MarkovEquilibrium.Branch.Generic
open Model FinitePrimitives Filter Topology
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 260000

variable (M : FiniteEconomy I I)

def mult (z : Triple × Triple) := canonicalNu (withMu M (marginal M z.1))
  (expPrice z.2).val (Dmd M z)

theorem mult_cont (h n : I) : Continuous (fun z => mult M z h n) := by
  have hq (k : I) : Continuous (fun z => canonicalQ M (expPrice z.2).val (Dmd M z) h k) := by
    apply Continuous.div
    · apply Continuous.mul continuous_const
      exact ((continuous_apply k).comp ((continuous_apply h).comp (dmd_cont M))).rpow_const
        fun z => Or.inl ((KKT M z).2.1 h k).ne'
    · exact (continuous_apply k).comp (continuous_subtype_val.comp (exp_cont.comp continuous_snd))
    · exact fun z => ((expPrice z.2).property k).ne'
  simp only [mult,canonicalNu,treeIncrement,canonicalQ,withMu]
  simp only [canonicalQ] at hq
  split_ifs
  · exact ((continuous_apply h).comp (continuous_subtype_val.comp
      ((marginal_cont M).comp continuous_fst))).sub (hq _)
  · exact (hq _).sub (hq _)

theorem location {w : Triple} {c ν : Plan} (hn : BranchCondition M w c ν) :
    ∀ᶠ z in 𝓝 ((1:Triple),w), 0 < mult M z 1 1 ∧
      ∀ h t, (h,t) ≠ ((1:I),(1:I)) → mult M z h t = 0 := by
  have hm : mult M (1,w) = ν := by
    simp only [mult,Dmd_ref M hn,map_ref]
    exact (finiteKKT_nu_canonical _ _ _ _ hn.multipliers).symm
  have hp : 0 < mult M (1,w) 1 1 := hm.symm ▸ hn.B_strict
  refine Eventually.and ((mult_cont M 1 1).continuousAt.eventually (lt_mem_nhds hp)) ?_
  apply eventually_all.mpr
  intro h
  apply eventually_all.mpr
  intro t
  by_cases he : (h,t) = ((1:I),(1:I))
  · exact Eventually.of_forall fun _ h => False.elim (h he)
  have hw : Continuous (fun z => finiteWealth M h (expPrice z.2).val (Dmd M z h) t) := by
    unfold finiteWealth
    apply continuous_finset_sum
    intro n _
    by_cases ha : M.tree.Ancestor t n
    · simp only [if_pos ha]
      exact ((continuous_apply n).comp (continuous_subtype_val.comp
        (exp_cont.comp continuous_snd))).mul
        (((continuous_apply n).comp ((continuous_apply h).comp (dmd_cont M))).sub continuous_const)
    · simp only [if_neg ha]
      exact continuous_const
  have hw' : 0 < finiteWealth M h (expPrice w).val (Dmd M (1,w) h) t := by
    rw [Dmd_ref M hn]
    exact hn.elsewhere_slack h t he
  have hn' := hw.continuousAt (x := ((1:Triple),w))
  filter_upwards [hn'.eventually (lt_mem_nhds hw')] with z hz _
  have he' := (KKT M z).2.2.2.2.2.2 h t
  simp only [mult,finiteWealth,withMu] at hz he' ⊢
  exact (mul_eq_zero.mp he').resolve_right hz.ne'

theorem selected_q {w : Triple} {c ν : Plan} (hn : BranchCondition M w c ν) :
    ∀ᶠ z in 𝓝 ((1:Triple),w), 0 < mult M z 1 1 ∧
      ∀ h t, effectiveQ (withMu M (marginal M z.1)) (mult M z) h t =
        (marginal M z.1).val h -
          (if h = 1 ∧ M.tree.Ancestor 1 t then mult M z 1 1 else 0) := by
  filter_upwards [location M hn] with z hz
  refine ⟨hz.1,?_⟩
  intro h t
  unfold effectiveQ withMu
  rw [Finset.sum_eq_single (1:I)]
  · by_cases he : h = 1
    · subst h; simp
    · simp [he,hz.2 h 1 (by simp [he])]
  · intro k _ hk
    simp [hz.2 h k (by simp [hk])]
  · simp

theorem exp_smooth (w : Triple) (t : I) :
    ContDiffAt ℝ 1 (fun z : Triple × Triple => (expPrice z.2).val t) (1,w) :=
  (contDiffAt_pi.mp (show ContDiffAt ℝ 1 Prod.snd ((1:Triple),w) from contDiffAt_snd) t).exp

theorem smooth_dmd {w : Triple} {c ν : Plan} (hn : BranchCondition M w c ν) :
    ContDiffAt ℝ 1 (Dmd M) (1,w) := by
  let B := Finset.univ.filter fun t => M.tree.Ancestor 1 t
  have hr (k : I) (r : ℝ) : ContDiffAt ℝ 1
      (fun z : Triple × Triple => ((expPrice z.2).val k)^r) (1,w) :=
    (exp_smooth w k).rpow_const_of_ne ((expPrice w).property k).ne'
  apply contDiffAt_pi.mpr
  intro h
  apply contDiffAt_pi.mpr
  intro t
  by_cases ht : h = 1 ∧ M.tree.Ancestor 1 t
  · have htB : t ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht.2⟩
    have hs : ContDiffAt ℝ 1
        (fun z : Triple × Triple => cesDemandOnBlock M h (expPrice z.2).val B t) (1,w) := by
      have hd : 0 < ∑ k ∈ B, (M.a h k)^(1 / M.gamma h) *
          ((expPrice w).val k)^(1 - 1 / M.gamma h) :=
        Finset.sum_pos (fun k _ => mul_pos (Real.rpow_pos_of_pos (M.a_pos _ _) _)
          (Real.rpow_pos_of_pos ((expPrice w).property k) _)) ⟨t,htB⟩
      unfold cesDemandOnBlock
      exact (((ContDiffAt.sum fun k _ => (exp_smooth w k).mul contDiffAt_const).mul
        contDiffAt_const).mul (hr t _)).div
        (ContDiffAt.sum fun k _ => contDiffAt_const.mul (hr k _)) hd.ne'
    apply hs.congr_of_eventuallyEq
    filter_upwards [selected_q M hn] with z hz
    have hq : effectiveQ (withMu M (marginal M z.1)) (mult M z) h t ≠
        (withMu M (marginal M z.1)).mu h := by
      rw [hz.2,if_pos ht]
      exact (sub_lt_self _ hz.1).ne
    have he := finiteKKT_demand_block_formula _ _ _ _ (KKT M z) h t hq
    change Dmd M z h t = cesDemandOnBlock M h (expPrice z.2).val
      (Finset.univ.filter (fun k => effectiveQ (withMu M (marginal M z.1)) (mult M z) h k =
        effectiveQ (withMu M (marginal M z.1)) (mult M z) h t)) t at he
    rw [he]
    congr 1
    ext k
    simp only [B,Finset.mem_filter,Finset.mem_univ,true_and,hz.2,if_pos ht]
    by_cases hk : M.tree.Ancestor 1 k
    · simp [ht.1,hk]
    · simp [hk, (sub_lt_self ((marginal M z.1).val h) hz.1).ne']
  · have hm : ContDiffAt ℝ 1
        (fun z : Triple × Triple => (marginal M z.1).val h) (1,w) :=
      (marginal_smooth M h).comp (f := Prod.fst) ((1:Triple),w) contDiffAt_fst
    have hs : ContDiffAt ℝ 1 (fun z : Triple × Triple =>
        (M.a h t)^(1/M.gamma h) * (expPrice z.2).val t ^ (-(1 / M.gamma h)) *
        (marginal M z.1).val h ^ (-(1 / M.gamma h))) (1,w) :=
      (contDiffAt_const.mul (hr t _)).mul
        (hm.rpow_const_of_ne ((marginal M 1).property h).ne')
    apply hs.congr_of_eventuallyEq
    filter_upwards [selected_q M hn] with z hz
    exact finiteKKT_demand_free_formula _ _ _ _ (KKT M z) h t
      (by rw [show canonicalNu _ _ _ = mult M z from rfl,hz.2,if_neg ht,sub_zero]; rfl)

theorem smooth_F {w : Triple} {c ν : Plan} (hn : BranchCondition M w c ν) :
    ContDiffAt ℝ 1 (F M) (1,w) :=
  contDiffAt_pi.mpr fun v => contDiffAt_const.sub (ContDiffAt.sum fun h _ =>
    contDiffAt_pi.mp (contDiffAt_pi.mp (smooth_dmd M hn) h) v)

end MarkovEquilibrium.Branch.Generic
