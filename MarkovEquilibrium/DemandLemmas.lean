import MarkovEquilibrium.DemandExistence
import MarkovEquilibrium.FiniteOptimality

/-!
# Finite-tree Lemmas 1 and 3 from the primitives

The parameter μ can be absorbed into the personal price vector. This
observation turns the fixed-μ continuity result into joint continuity.
-/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace MarkovEquilibrium.FinitePrimitives
open Model
variable {H N : Type*} [Fintype H] [Fintype N]

def withMu (M : FiniteEconomy H N) (μ : PriceDomain H) : FiniteEconomy H N :=
  { M with mu := μ.val, mu_pos := μ.property }

def personalPrice (M : FiniteEconomy H N) (h : H) (μ : PriceDomain H) (p : PriceDomain N) :
    PriceDomain N :=
  ⟨fun n => μ.val h / M.mu h * p.val n, fun n =>
    mul_pos (div_pos (μ.property h) (M.mu_pos h)) (p.property n)⟩

theorem personalPrice_continuous (M : FiniteEconomy H N) (h : H) :
    Continuous (fun w : PriceDomain H × PriceDomain N => personalPrice M h w.1 w.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  exact (((continuous_apply h).comp (continuous_subtype_val.comp continuous_fst)).div_const _).mul
    ((continuous_apply n).comp (continuous_subtype_val.comp continuous_snd))

theorem withMu_feasible (M : FiniteEconomy H N) (h : H) (μ : PriceDomain H)
    (p : PriceDomain N) (c : N → ℝ) :
    FiniteFeasible M h (personalPrice M h μ p).val c ↔
    FiniteFeasible (withMu M μ) h p.val c := by
  have hs (v : N) : finiteWealth M h (personalPrice M h μ p).val c v =
      (μ.val h / M.mu h) * finiteWealth (withMu M μ) h p.val c v := by
    simp only [finiteWealth, personalPrice, withMu, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> ring
  have hp := div_pos (μ.property h) (M.mu_pos h)
  simp only [FiniteFeasible, hs, mul_nonneg_iff_of_pos_left hp]

theorem withMu_objective (M : FiniteEconomy H N) (h : H) (μ : PriceDomain H)
    (p : PriceDomain N) (c : N → ℝ) :
    auxiliaryObjective M h (personalPrice M h μ p).val c =
    auxiliaryObjective (withMu M μ) h p.val c := by
  have hprice : M.mu h * (∑ n, (personalPrice M h μ p).val n * c n) =
      μ.val h * (∑ n, p.val n * c n) := by
    simp only [personalPrice, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    have hne := (M.mu_pos h).ne'
    field_simp
    ring
  simp only [auxiliaryObjective, withMu, hprice]

theorem demand_optimal (M : FiniteEconomy H N) (p : PriceDomain N) (h : H) :
    IsAuxiliaryDemand M h p.val (demand M p h) := by
  obtain ⟨nu, hn⟩ := demand_has_kkt M p
  exact finiteKKT_isAuxiliaryDemand M p.val _ nu hn h

theorem demand_rescale (M : FiniteEconomy H N) (h : H) (μ : PriceDomain H)
    (p : PriceDomain N) :
    demand (withMu M μ) p h = demand M (personalPrice M h μ p) h := by
  obtain ⟨nu, hn⟩ := demand_has_kkt M (personalPrice M h μ p)
  apply auxiliaryDemand_eq_KKT M _ _ _ hn h
  simpa only [IsAuxiliaryDemand, withMu_feasible, withMu_objective] using
    demand_optimal (withMu M μ) p h

/-- Joint continuity of all household demands in the incoming parameters and
the prices, on the positive orthants. -/
theorem demand_joint_continuous (M : FiniteEconomy H N) :
    Continuous (fun w : PriceDomain H × PriceDomain N => demand (withMu M w.1) w.2) := by
  apply continuous_pi
  intro h
  simp_rw [demand_rescale M h]
  exact (continuous_apply h).comp ((demand_continuous M).comp (personalPrice_continuous M h))

/-- Lemma 1. KKT, positivity, uniqueness on the full feasible set, and finite
consistent block selection for the same jointly continuous demand. -/
theorem finite_demand_from_primitives (M : FiniteEconomy H N) :
    Continuous (fun w : PriceDomain H × PriceDomain N => demand (withMu M w.1) w.2) ∧
    ∀ p : PriceDomain N,
      (∃ nu, FiniteKKT M p.val (demand M p) nu) ∧
      (∀ h n, 0 < demand M p h n) ∧
      (∀ h : H, ∀ c, IsAuxiliaryDemand M h p.val c ↔ c = demand M p h) ∧
      (∃ b : ConsistentBranch M, branchDemand M b.val p = demand M p) := by
  refine ⟨demand_joint_continuous M, ?_⟩
  intro p
  obtain ⟨nu, hn⟩ := demand_has_kkt M p
  refine ⟨⟨nu, hn⟩, hn.2.1, ?_, finiteKKT_exists_consistent_branch M p _ nu hn⟩
  intro h c
  exact ⟨auxiliaryDemand_eq_KKT M _ _ _ hn h c, fun he => he.symm ▸ demand_optimal M p h⟩

/-- Lemma 3(a). No aggregate restriction on the other agents is needed. -/
theorem finite_household_energy_from_primitives (M : FiniteEconomy H N)
    (h : H) (hgamma : M.gamma h ≤ 2) (x y : PriceDomain N) :
    0 ≤ ∑ n, (x.val n - y.val n) *
      (householdResidual M (demand M) x h n - householdResidual M (demand M) y h n) :=
  finiteKKT_household_energy M _ (demand_has_kkt M) h hgamma x y

/-- Lemma 3(b), global aggregate monotonicity. -/
theorem finite_aggregate_energy_from_primitives (M : FiniteEconomy H N)
    (hgamma : ∀ h, M.gamma h ≤ 2) (x y : PriceDomain N) :
    (∑ n, (M.resources n - ∑ h, M.floor h n) * (x.val n - y.val n) ^ 2) ≤
      ∑ n, (x.val n - y.val n) *
        (aggregateResidual M (demand M) x n - aggregateResidual M (demand M) y n) :=
  finiteKKT_aggregate_energy M _ (demand_has_kkt M) hgamma x y

/-- Lemma 3(b), uniqueness for the actual auxiliary optimization problem. -/
theorem finite_clearing_unique_from_primitives (M : FiniteEconomy H N)
    (hgamma : ∀ h, M.gamma h ≤ 2) (p q : N → ℝ) (c d : H → N → ℝ)
    (hc : IsFiniteClearing M p c) (hd : IsFiniteClearing M q d) : p = q ∧ c = d :=
  finite_clearing_unique M (finiteKKT_exists M) hgamma p q c d hc hd

/-- Uniqueness also includes the multipliers. -/
theorem finite_clearing_kkt_unique_from_primitives (M : FiniteEconomy H N)
    (hgamma : ∀ h, M.gamma h ≤ 2) (p q : N → ℝ) (c d nu xi : H → N → ℝ)
    (hc : FiniteKKT M p c nu) (hd : FiniteKKT M q d xi)
    (hclearc : ∀ n, ∑ h, c h n = M.resources n)
    (hcleard : ∀ n, ∑ h, d h n = M.resources n) : p = q ∧ c = d ∧ nu = xi := by
  obtain ⟨rfl, rfl⟩ := finiteKKT_clearing_unique M (finiteKKT_exists M)
    hgamma p q c d nu xi hc hd hclearc hcleard
  exact ⟨rfl, rfl, (finiteKKT_nu_canonical M p c nu hc).trans
    (finiteKKT_nu_canonical M p c xi hd).symm⟩

end MarkovEquilibrium.FinitePrimitives
