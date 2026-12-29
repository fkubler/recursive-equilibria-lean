import MarkovEquilibrium.DemandQuadratic
import MarkovEquilibrium.FiniteEnergy

/-!
# Finite CRRA KKT existence, with no price or exponent bound

The nonnegative increments found in DemandQuadratic lift to the actual
canonical multipliers in the optimization model. This discharges the
FiniteKKTExistence argument of the earlier formalization.
-/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace MarkovEquilibrium.FinitePrimitives
open Model Compatibility

variable {H N : Type*} [Fintype H] [Fintype N]

private theorem power_to_increment
    (T : RootedTree N) (μ g : ℝ) (hμ : 0 < μ) (hg : 0 < g)
    (y : N → ℝ) (hy : ∀ n, 0 ≤ y n) (n : N) :
    let q := fun i => (μ ^ ((-g)⁻¹) + ancestorSum T y i) ^ (-g)
    0 ≤ treeIncrement T μ q n ∧ (y n = 0 → treeIncrement T μ q n = 0) := by
  let r := μ ^ ((-g)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hμ _
  have hrg : r ^ (-g) = μ := Real.rpow_inv_rpow hμ.le (neg_ne_zero.mpr hg.ne')
  let q := fun i => (r + ancestorSum T y i) ^ (-g)
  let z := if n = T.root then r else r + ancestorSum T y (T.parent n)
  have hz : 0 < z := by
    dsimp only [z]
    split_ifs
    · exact hr
    · apply add_pos_of_pos_of_nonneg hr
      apply Finset.sum_nonneg
      intro i _
      split_ifs
      · exact hy i
      · exact le_rfl
  have he : treeIncrement T μ q n = z ^ (-g) - (z + y n) ^ (-g) := by
    by_cases heq : n = T.root
    · simp only [treeIncrement, q, z, heq, ↓reduceIte, ancestorSum_root, hrg]
    · have hident : r + ancestorSum T y n = (r + ancestorSum T y (T.parent n)) + y n := by
        rw [ancestorSum_edge T y n heq]
        ring
      simp only [treeIncrement, q, z, heq, ↓reduceIte, hident]
  change 0 ≤ treeIncrement T μ q n ∧ (y n = 0 → treeIncrement T μ q n = 0)
  rw [he]
  exact ⟨sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hz
    (le_add_of_nonneg_right (hy n)) (neg_nonpos.mpr hg.le)), fun h => by simp [h]⟩

/-- Lemma 1, existence of the full multiplier system. The economic assumptions
are exactly those of FiniteEconomy, including weakly nonnegative floors. -/
theorem finiteKKT_exists (M : FiniteEconomy H N) : FiniteKKTExistence M := by
  intro p
  let z := fun h n => (p.val n / M.a h n) ^ ((-M.gamma h)⁻¹)
  let r := fun h => M.mu h ^ ((-M.gamma h)⁻¹)
  have hz (h : H) (n : N) : 0 < z h n :=
    Real.rpow_pos_of_pos (div_pos (p.property n) (M.a_pos h n)) _
  have hr (h : H) : 0 < r h := Real.rpow_pos_of_pos (M.mu_pos h) _
  let b := fun h n => p.val n * z h n
  let d := fun h n => p.val n * M.floor h n
  choose y hy hsol using (fun h => power_weight_solution M.tree (r h) (b h) (d h)
    (hr h) (fun n => mul_pos (p.property n) (hz h n)))
  let x := fun h n => r h + ancestorSum M.tree (y h) n
  have hx (h : H) (n : N) : 0 < x h n := by
    apply add_pos_of_pos_of_nonneg (hr h)
    apply Finset.sum_nonneg
    intro k _
    split_ifs
    · exact hy h k
    · exact le_rfl
  let c := fun h n => z h n * x h n
  have hc (h : H) (n : N) : 0 < c h n := mul_pos (hz h n) (hx h n)
  have hq (h : H) : canonicalQ M p.val c h = fun n => (x h n) ^ (-M.gamma h) := by
    funext n
    have hpow : z h n ^ (-M.gamma h) = p.val n / M.a h n :=
      Real.rpow_inv_rpow (div_pos (p.property n) (M.a_pos h n)).le
        (neg_ne_zero.mpr (M.gamma_pos h).ne')
    change M.a h n * (z h n * x h n) ^ (-M.gamma h) / p.val n = _
    rw [Real.mul_rpow (hz h n).le (hx h n).le, hpow]
    have ha := (M.a_pos h n).ne'
    have hp := (p.property n).ne'
    field_simp
  have hw (h : H) (v : N) : 0 ≤ finiteWealth M h p.val (c h) v ∧
      (y h v = 0 ∨ finiteWealth M h p.val (c h) v = 0) := by
    have hident : finiteWealth M h p.val (c h) v =
        ∑ n, if M.tree.Ancestor v n then b h n * x h n - d h n else 0 := by
      unfold finiteWealth
      apply Finset.sum_congr rfl
      intro n _
      simp only [b, d, c, mul_sub, mul_assoc]
    rw [hident]
    exact hsol h v
  have hnu (h : H) (n : N) : 0 ≤ canonicalNu M p.val c h n ∧
      (y h n = 0 → canonicalNu M p.val c h n = 0) := by
    unfold canonicalNu
    rw [hq]
    exact power_to_increment M.tree _ _ (M.mu_pos h) (M.gamma_pos h) (y h) (hy h) n
  refine ⟨c, (exists_finiteKKT_iff_reduced M p.val c p.property hc).mpr ?_⟩
  refine ⟨fun h n => (hw h n).1, fun h n => (hnu h n).1, ?_⟩
  intro h n
  exact mul_eq_zero.mpr ((hw h n).2.imp_left (hnu h n).2)

/-- The canonical continuous demand profile, now constructed without a KKT
existence assumption. -/
def demand (M : FiniteEconomy H N) (p : PriceDomain N) : H → N → ℝ :=
  Classical.choose (finiteKKT_exists M p)

theorem demand_has_kkt (M : FiniteEconomy H N) (p : PriceDomain N) :
    ∃ nu, FiniteKKT M p.val (demand M p) nu :=
  Classical.choose_spec (finiteKKT_exists M p)

theorem demand_continuous (M : FiniteEconomy H N) : Continuous (demand M) :=
  finiteKKT_demand_continuous M (demand M) (demand_has_kkt M)

end MarkovEquilibrium.FinitePrimitives
