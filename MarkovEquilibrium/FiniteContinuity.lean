import MarkovEquilibrium.FinitePrimitives

/-!
# Continuity of finite KKT demand from primitives

Demand is covered by finitely many explicit positive CES/free formulas. Each
formula's KKT domain is closed because all its inequalities and complementarity
equations are continuous. Uniqueness proved in `FinitePrimitives` pastes these
formulas into a continuous function. Only existence of KKT solutions is assumed.
-/

noncomputable section
open scoped BigOperators Topology
open Set
attribute [local instance] Classical.propDecidable

namespace MarkovEquilibrium.FinitePrimitives
open Model

variable {H N : Type*} [Fintype H] [Fintype N]

abbrev PriceDomain (N : Type*) := {p : N → ℝ // PositivePrice p}

def canonicalQ (M : FiniteEconomy H N) (p : N → ℝ) (c : H → N → ℝ)
    (h : H) (n : N) : ℝ := M.a h n * Real.rpow (c h n) (-M.gamma h) / p n

def canonicalNu (M : FiniteEconomy H N) (p : N → ℝ) (c : H → N → ℝ)
    (h : H) : N → ℝ := treeIncrement M.tree (M.mu h) (canonicalQ M p c h)

theorem canonical_effectiveQ (M : FiniteEconomy H N) (p : N → ℝ)
    (c : H → N → ℝ) (h : H) (n : N) :
    effectiveQ M (canonicalNu M p c) h n = canonicalQ M p c h n := by
  change M.mu h - ancestorSum M.tree
    (treeIncrement M.tree (M.mu h) (canonicalQ M p c h)) n = _
  rw [ancestorSum_treeIncrement]
  ring

theorem finiteKKT_effectiveQ_canonical (M : FiniteEconomy H N)
    (p : N → ℝ) (c nu : H → N → ℝ) (hc : FiniteKKT M p c nu)
    (h : H) (n : N) : effectiveQ M nu h n = canonicalQ M p c h n := by
  unfold canonicalQ
  apply (eq_div_iff (hc.1 n).ne').mpr
  simpa only [mul_comm] using (hc.2.2.2.2.2.1 h n).symm

theorem finiteKKT_nu_canonical (M : FiniteEconomy H N)
    (p : N → ℝ) (c nu : H → N → ℝ) (hc : FiniteKKT M p c nu) :
    nu = canonicalNu M p c := by
  funext h n
  unfold canonicalNu treeIncrement
  split_ifs with hn
  · subst n
    rw [← finiteKKT_effectiveQ_canonical M p c nu hc, effectiveQ_root]
    ring
  · rw [← finiteKKT_effectiveQ_canonical M p c nu hc,
      ← finiteKKT_effectiveQ_canonical M p c nu hc, effectiveQ_edge M nu h n hn]
    ring

def ReducedFiniteKKT (M : FiniteEconomy H N) (p : N → ℝ) (c : H → N → ℝ) : Prop :=
  (∀ h n, 0 ≤ finiteWealth M h p (c h) n) ∧
  (∀ h n, 0 ≤ canonicalNu M p c h n) ∧
  ∀ h n, canonicalNu M p c h n * finiteWealth M h p (c h) n = 0

theorem exists_finiteKKT_iff_reduced (M : FiniteEconomy H N)
    (p : N → ℝ) (c : H → N → ℝ) (hp : PositivePrice p) (hc : ∀ h n, 0 < c h n) :
    (∃ nu, FiniteKKT M p c nu) ↔ ReducedFiniteKKT M p c := by
  constructor
  · rintro ⟨nu, hk⟩
    have hnu := finiteKKT_nu_canonical M p c nu hk
    exact ⟨fun h n => (hk.2.2.1 h).2 n, hnu ▸ hk.2.2.2.1, hnu ▸ hk.2.2.2.2.2.2⟩
  · rintro ⟨hbudget, hnu, hcomp⟩
    refine ⟨canonicalNu M p c, hp, hc, ?_, hnu, ?_, ?_, hcomp⟩
    · exact fun h => ⟨fun n => (hc h n).le, hbudget h⟩
    · intro h n
      rw [canonical_effectiveQ]
      exact div_pos (mul_pos (M.a_pos h n) (Real.rpow_pos_of_pos (hc h n) _)) (hp n)
    · intro h n
      rw [canonical_effectiveQ, canonicalQ]
      exact (mul_div_cancel₀ _ (hp n).ne').symm

def BoundBlock (M : FiniteEconomy H N) (h : H) (n : N) :=
  {B : Finset N // n ∈ B ∧ ∃ k ∈ B, 0 < M.floor h k}

def CoordinateBranch (M : FiniteEconomy H N) (h : H) (n : N) := Option (BoundBlock M h n)

instance (M : FiniteEconomy H N) (h : H) (n : N) : Fintype (CoordinateBranch M h n) := by
  classical
  unfold CoordinateBranch BoundBlock
  infer_instance

def DemandBranch (M : FiniteEconomy H N) := (h : H) → (n : N) → CoordinateBranch M h n

instance (M : FiniteEconomy H N) : Fintype (DemandBranch M) := by
  classical
  unfold DemandBranch
  infer_instance

def coordinateDemand (M : FiniteEconomy H N) (h : H) (n : N)
    (b : CoordinateBranch M h n) (p : PriceDomain N) : ℝ :=
  match b with
  | none => Real.rpow (M.a h n) (1 / M.gamma h) * Real.rpow (p.val n) (-(1 / M.gamma h)) *
      Real.rpow (M.mu h) (-(1 / M.gamma h))
  | some B => cesDemandOnBlock M h p.val B.val n

def branchDemand (M : FiniteEconomy H N) (b : DemandBranch M)
    (p : PriceDomain N) : H → N → ℝ := fun h n => coordinateDemand M h n (b h n) p

theorem block_income_positive (M : FiniteEconomy H N) (h : H) (n : N)
    (B : BoundBlock M h n) (p : PriceDomain N) :
    0 < ∑ k ∈ B.val, p.val k * M.floor h k := by
  obtain ⟨k, hk, he⟩ := B.property.2
  apply lt_of_lt_of_le (mul_pos (p.property k) he)
  exact Finset.single_le_sum (fun j _ => mul_nonneg (p.property j).le (M.floor_nonneg h j)) hk

theorem block_denominator_positive (M : FiniteEconomy H N) (h : H) (n : N)
    (B : BoundBlock M h n) (p : PriceDomain N) :
    0 < ∑ k ∈ B.val, Real.rpow (M.a h k) (1 / M.gamma h) *
      Real.rpow (p.val k) (1 - 1 / M.gamma h) := by
  apply Finset.sum_pos
  · intro k _
    exact mul_pos (Real.rpow_pos_of_pos (M.a_pos h k) _)
      (Real.rpow_pos_of_pos (p.property k) _)
  · exact ⟨n, B.property.1⟩

theorem coordinateDemand_positive (M : FiniteEconomy H N) (h : H) (n : N)
    (b : CoordinateBranch M h n) (p : PriceDomain N) : 0 < coordinateDemand M h n b p := by
  cases b with
  | none =>
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (M.a_pos h n) _)
      (Real.rpow_pos_of_pos (p.property n) _)) (Real.rpow_pos_of_pos (M.mu_pos h) _)
  | some B =>
    unfold coordinateDemand cesDemandOnBlock
    exact div_pos (mul_pos (mul_pos (block_income_positive M h n B p)
      (Real.rpow_pos_of_pos (M.a_pos h n) _))
      (Real.rpow_pos_of_pos (p.property n) _)) (block_denominator_positive M h n B p)

theorem coordinateDemand_continuous (M : FiniteEconomy H N) (h : H) (n : N)
    (b : CoordinateBranch M h n) : Continuous (coordinateDemand M h n b) := by
  have hp : ∀ k : N, Continuous (fun p : PriceDomain N => p.val k) :=
    fun k => (continuous_apply k).comp continuous_subtype_val
  cases b with
  | none =>
    exact (continuous_const.mul ((hp n).rpow_const (fun p => Or.inl (p.property n).ne'))).mul
      continuous_const
  | some B =>
    unfold coordinateDemand cesDemandOnBlock
    apply Continuous.div
    · exact ((continuous_finset_sum _ (fun k _ => (hp k).mul continuous_const)).mul
        continuous_const).mul ((hp n).rpow_const (fun p => Or.inl (p.property n).ne'))
    · exact continuous_finset_sum _ fun k _ =>
        continuous_const.mul ((hp k).rpow_const (fun p => Or.inl (p.property k).ne'))
    · intro p
      exact (block_denominator_positive M h n B p).ne'

theorem branchDemand_positive (M : FiniteEconomy H N) (b : DemandBranch M)
    (p : PriceDomain N) : ∀ h n, 0 < branchDemand M b p h n :=
  fun h n => coordinateDemand_positive M h n (b h n) p

theorem branchDemand_continuous (M : FiniteEconomy H N) (b : DemandBranch M) :
    Continuous (branchDemand M b) := by
  apply continuous_pi
  intro h
  apply continuous_pi
  intro n
  exact coordinateDemand_continuous M h n (b h n)

theorem finiteKKT_exists_branch (M : FiniteEconomy H N)
    (p : PriceDomain N) (c nu : H → N → ℝ) (hc : FiniteKKT M p.val c nu) :
    ∃ b : DemandBranch M, branchDemand M b p = c := by
  have hex : ∀ h n, ∃ b : CoordinateBranch M h n, coordinateDemand M h n b p = c h n := by
    intro h n
    by_cases hfree : effectiveQ M nu h n = M.mu h
    · exact ⟨none, (finiteKKT_demand_free_formula M p.val c nu hc h n hfree).symm⟩
    · let B := Finset.univ.filter (fun k => effectiveQ M nu h k = effectiveQ M nu h n)
      have hn : n ∈ B := by simp [B]
      have he : ∃ k ∈ B, 0 < M.floor h k := by
        by_contra hno
        push_neg at hno
        have hzero : ∀ k ∈ B, M.floor h k = 0 :=
          fun k hk => le_antisymm (hno k hk) (M.floor_nonneg h k)
        have hpos : 0 < ∑ k ∈ B, p.val k * c h k := by
          apply Finset.sum_pos
          · exact fun k _ => mul_pos (p.property k) (hc.2.1 h k)
          · exact ⟨n, hn⟩
        have hbudget := q_level_budget M p.val c nu hc h (effectiveQ M nu h n) hfree
        change (∑ k ∈ B, p.val k * c h k) = ∑ k ∈ B, p.val k * M.floor h k at hbudget
        have hz : (∑ k ∈ B, p.val k * M.floor h k) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          rw [hzero k hk, mul_zero]
        rw [hbudget, hz] at hpos
        exact (lt_irrefl 0) hpos
      refine ⟨some ⟨B, hn, he⟩, ?_⟩
      exact (finiteKKT_demand_block_formula M p.val c nu hc h n hfree).symm
  choose b hb using hex
  exact ⟨b, funext fun h => funext fun n => hb h n⟩

theorem branch_wealth_continuous (M : FiniteEconomy H N) (b : DemandBranch M)
    (h : H) (n : N) :
    Continuous (fun p : PriceDomain N => finiteWealth M h p.val (branchDemand M b p h) n) := by
  unfold finiteWealth
  apply continuous_finset_sum
  intro k _
  split_ifs
  · exact ((continuous_apply k).comp continuous_subtype_val).mul
      ((coordinateDemand_continuous M h k (b h k)).sub continuous_const)
  · exact continuous_const

theorem branch_q_continuous (M : FiniteEconomy H N) (b : DemandBranch M)
    (h : H) (n : N) :
    Continuous (fun p : PriceDomain N => canonicalQ M p.val (branchDemand M b p) h n) := by
  unfold canonicalQ
  exact (continuous_const.mul ((coordinateDemand_continuous M h n (b h n)).rpow_const
    (fun p => Or.inl (coordinateDemand_positive M h n (b h n) p).ne'))).div
      ((continuous_apply n).comp continuous_subtype_val) (fun p => (p.property n).ne')

theorem branch_nu_continuous (M : FiniteEconomy H N) (b : DemandBranch M)
    (h : H) (n : N) :
    Continuous (fun p : PriceDomain N => canonicalNu M p.val (branchDemand M b p) h n) := by
  unfold canonicalNu treeIncrement
  split_ifs
  · exact continuous_const.sub (branch_q_continuous M b h n)
  · exact (branch_q_continuous M b h (M.tree.parent n)).sub (branch_q_continuous M b h n)

theorem branch_kkt_domain_closed (M : FiniteEconomy H N) (b : DemandBranch M) :
    IsClosed {p : PriceDomain N | ReducedFiniteKKT M p.val (branchDemand M b p)} := by
  have hw : IsClosed {p : PriceDomain N |
      ∀ h n, 0 ≤ finiteWealth M h p.val (branchDemand M b p h) n} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun h => isClosed_iInter fun n =>
      isClosed_le continuous_const (branch_wealth_continuous M b h n)
  have hnu : IsClosed {p : PriceDomain N |
      ∀ h n, 0 ≤ canonicalNu M p.val (branchDemand M b p) h n} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun h => isClosed_iInter fun n =>
      isClosed_le continuous_const (branch_nu_continuous M b h n)
  have hcomp : IsClosed {p : PriceDomain N | ∀ h n,
      canonicalNu M p.val (branchDemand M b p) h n *
        finiteWealth M h p.val (branchDemand M b p h) n = 0} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun h => isClosed_iInter fun n =>
      isClosed_eq ((branch_nu_continuous M b h n).mul (branch_wealth_continuous M b h n))
        continuous_const
  exact hw.inter (hnu.inter hcomp)

/-- Demand continuity follows from the model's CRRA equations and finite tree
budgets. The sole premise on `D` is that its values have KKT witnesses; uniqueness,
closedness and continuity are conclusions proved from the primitives. -/
theorem finiteKKT_demand_continuous (M : FiniteEconomy H N)
    (D : PriceDomain N → H → N → ℝ)
    (hex : ∀ p, ∃ nu, FiniteKKT M p.val (D p) nu) : Continuous D := by
  let A : DemandBranch M → Set (PriceDomain N) :=
    fun b => {p | ReducedFiniteKKT M p.val (branchDemand M b p)}
  have hcover : (⋃ b, A b) = univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨nu, hnu⟩ := hex p
    obtain ⟨b, hb⟩ := finiteKKT_exists_branch M p (D p) nu hnu
    apply Set.mem_iUnion.mpr
    refine ⟨b, ?_⟩
    change ReducedFiniteKKT M p.val (branchDemand M b p)
    apply (exists_finiteKKT_iff_reduced M p.val (branchDemand M b p)
      p.property (branchDemand_positive M b p)).mp
    exact ⟨nu, hb.symm ▸ hnu⟩
  have hcont : ∀ b, ContinuousOn D (A b) := by
    intro b
    apply (branchDemand_continuous M b).continuousOn.congr
    intro p hp
    obtain ⟨nu, hnu⟩ := (exists_finiteKKT_iff_reduced M p.val (branchDemand M b p)
      p.property (branchDemand_positive M b p)).mpr hp
    obtain ⟨xi, hxi⟩ := hex p
    exact (finiteKKT_consumption_unique M p.val (branchDemand M b p) (D p) nu xi hnu hxi).symm
  exact (locallyFinite_of_finite A).continuous hcover (branch_kkt_domain_closed M) hcont

end MarkovEquilibrium.FinitePrimitives
