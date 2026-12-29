import Mathlib

/-!
# Economic definitions

These are definitions, not assertions that the economic existence and regularity
claims have been proved. The CRRA utility is extended-real-valued at zero, so
the nonnegative consumption domain in the paper is retained exactly.
-/

noncomputable section
open scoped BigOperators

namespace MarkovEquilibrium
namespace Model

/-- Utility at zero is minus infinity when gamma is at least one. -/
def utility (gamma c : ℝ) : EReal :=
  if c ≤ 0 then (if gamma < 1 then 0 else ⊥)
  else if gamma = 1 then (Real.log c : EReal)
  else (Real.rpow c (1 - gamma) / (1 - gamma) : ℝ)

structure RootedTree (N : Type*) where
  root : N
  parent : N → N
  depth : N → ℕ
  parent_root : parent root = root
  depth_root : depth root = 0
  depth_eq_zero : ∀ n, depth n = 0 → n = root
  depth_parent : ∀ n, n ≠ root → depth (parent n) + 1 = depth n

def RootedTree.Ancestor {N : Type*} (T : RootedTree N) (v n : N) : Prop :=
  ∃ k : ℕ, k ≤ T.depth n ∧ (T.parent^[k]) n = v

structure FiniteEconomy (H N : Type*) [Fintype H] [Fintype N] where
  households_nonempty : Nonempty H
  tree : RootedTree N
  gamma : H → ℝ
  gamma_pos : ∀ h, 0 < gamma h
  a : H → N → ℝ
  a_pos : ∀ h n, 0 < a h n
  floor : H → N → ℝ
  floor_nonneg : ∀ h n, 0 ≤ floor h n
  resources : N → ℝ
  slack_pos : ∀ n, 0 < resources n - ∑ h, floor h n
  mu : H → ℝ
  mu_pos : ∀ h, 0 < mu h

variable {H N : Type*} [Fintype H] [Fintype N]

def PositivePrice (p : N → ℝ) : Prop := ∀ n, 0 < p n

def finiteWealth (M : FiniteEconomy H N) (h : H) (p c : N → ℝ) (v : N) : ℝ := by
  classical
  exact ∑ n, if M.tree.Ancestor v n then p n * (c n - M.floor h n) else 0

def FiniteFeasible (M : FiniteEconomy H N) (h : H) (p c : N → ℝ) : Prop :=
  (∀ n, 0 ≤ c n) ∧ ∀ v, 0 ≤ finiteWealth M h p c v

def auxiliaryObjective (M : FiniteEconomy H N) (h : H) (p c : N → ℝ) : EReal :=
  (∑ n, (M.a h n : EReal) * utility (M.gamma h) (c n)) -
    ((M.mu h * ∑ n, p n * c n : ℝ) : EReal)

def IsAuxiliaryDemand (M : FiniteEconomy H N) (h : H) (p c : N → ℝ) : Prop :=
  FiniteFeasible M h p c ∧
    ∀ other, FiniteFeasible M h p other →
      auxiliaryObjective M h p other ≤ auxiliaryObjective M h p c

def IsFiniteClearing (M : FiniteEconomy H N) (p : N → ℝ)
    (c : H → N → ℝ) : Prop :=
  PositivePrice p ∧ (∀ h, IsAuxiliaryDemand M h p (c h)) ∧
    ∀ n, ∑ h, c h n = M.resources n

def effectiveQ (M : FiniteEconomy H N) (nu : H → N → ℝ) (h : H) (n : N) : ℝ := by
  classical
  exact M.mu h - ∑ v, if M.tree.Ancestor v n then nu h v else 0

def FiniteKKT (M : FiniteEconomy H N) (p : N → ℝ)
    (c nu : H → N → ℝ) : Prop :=
  PositivePrice p ∧ (∀ h n, 0 < c h n) ∧
  (∀ h, FiniteFeasible M h p (c h)) ∧
  (∀ h n, 0 ≤ nu h n) ∧ (∀ h n, 0 < effectiveQ M nu h n) ∧
  (∀ h n, M.a h n * Real.rpow (c h n) (-M.gamma h) =
    p n * effectiveQ M nu h n) ∧
  ∀ h n, nu h n * finiteWealth M h p (c h) n = 0

def cesDemandOnBlock (M : FiniteEconomy H N) (h : H) (p : N → ℝ)
    (B : Finset N) (n : N) : ℝ :=
  (∑ k ∈ B, p k * M.floor h k) * Real.rpow (M.a h n) (1 / M.gamma h) *
    Real.rpow (p n) (-(1 / M.gamma h)) /
    (∑ k ∈ B, Real.rpow (M.a h k) (1 / M.gamma h) *
      Real.rpow (p k) (1 - 1 / M.gamma h))

def normalizedInverse (q : H → ℝ) : H → ℝ :=
  fun h => (q h)⁻¹ / ∑ j, (q j)⁻¹

def WeightDomain : Set (H → ℝ) :=
  {w | (∀ h, 0 < w h) ∧ ∑ h, w h = 1}

theorem normalizedInverse_mem [Nonempty H] (q : H → ℝ) (hq : ∀ h, 0 < q h) :
    normalizedInverse q ∈ (WeightDomain : Set (H → ℝ)) := by
  have hsum : 0 < ∑ j, (q j)⁻¹ :=
    Finset.sum_pos (fun h _ => inv_pos.mpr (hq h)) Finset.univ_nonempty
  constructor
  · intro h
    exact div_pos (inv_pos.mpr (hq h)) hsum
  · simp only [normalizedInverse, ← Finset.sum_div]
    exact div_self (ne_of_gt hsum)

section Infinite

variable {S : Type*} [Fintype S]

structure Economy (H S : Type*) [Fintype H] [Fintype S] where
  beta : ℝ
  beta_pos : 0 < beta
  beta_lt_one : beta < 1
  gamma : H → ℝ
  gamma_pos : ∀ h, 0 < gamma h
  taste : H → S → ℝ
  taste_pos : ∀ h s, 0 < taste h s
  floor : H → S → ℝ
  floor_pos : ∀ h s, 0 < floor h s
  pledgeable : H → S → ℝ
  pledgeable_nonneg : ∀ h s, 0 ≤ pledgeable h s
  pledgeable_sum_pos : ∀ s, 0 < ∑ h, pledgeable h s
  transition : S → S → ℝ
  transition_nonneg : ∀ s t, 0 ≤ transition s t
  transition_sum : ∀ s, ∑ t, transition s t = 1

def Economy.endowment (M : Economy H S) (h : H) (s : S) : ℝ :=
  M.floor h s + M.pledgeable h s

def Economy.resources (M : Economy H S) (s : S) : ℝ := ∑ h, M.endowment h s

def Economy.slack (M : Economy H S) (s : S) : ℝ := ∑ h, M.pledgeable h s

/-- All nodes here have positive probability; zero-probability nodes are omitted.
The transition fields rule out additional branching at a fixed successor shock. -/
structure EventTree (M : Economy H S) (N : Type*) extends RootedTree N where
  shock : N → S
  probability : N → ℝ
  probability_pos : ∀ n, 0 < probability n
  probability_root : probability root = 1
  children : N → Finset N
  child_iff : ∀ n m, m ∈ children n ↔ m ≠ root ∧ parent m = n
  child_probability : ∀ n m, m ∈ children n →
    probability m = probability n * M.transition (shock n) (shock m)
  successor : ∀ n s, 0 < M.transition (shock n) s →
    ∃! m, m ∈ children n ∧ shock m = s

variable {J : Type*} [Countable J]

def discountProbability (M : Economy H S) (T : EventTree M J) (n : J) : ℝ :=
  M.beta ^ T.depth n * T.probability n

/-- Paper section 2. Household-specific state tastes multiply common discounted probability. -/
def utilityWeight (M : Economy H S) (T : EventTree M J) (h : H) (n : J) : ℝ :=
  discountProbability M T n * M.taste h (T.shock n)

theorem utilityWeight_pos (M : Economy H S) (T : EventTree M J) (h : H) (n : J) :
    0 < utilityWeight M T h n :=
  mul_pos (mul_pos (pow_pos M.beta_pos _) (T.probability_pos n)) (M.taste_pos h _)

def infiniteWealth (M : Economy H S) (T : EventTree M J)
    (h : H) (p c : J → ℝ) (v : J) : ℝ := by
  classical
  exact ∑' n, if T.toRootedTree.Ancestor v n then p n * (c n - M.floor h (T.shock n)) else 0

/-- Summability is explicit; Lean's default value for a divergent real tsum
must not be used to interpret a budget. -/
def HouseholdFeasible (M : Economy H S) (T : EventTree M J)
    (h : H) (p c : J → ℝ) : Prop :=
  (∀ n, 0 ≤ c n) ∧ Summable (fun n => p n * c n) ∧
  Summable (fun n => p n * M.endowment h (T.shock n)) ∧
  Summable (fun n => (utilityWeight M T h n : EReal) * utility (M.gamma h) (c n)) ∧
  (∑' n, p n * c n) ≤ (∑' n, p n * M.endowment h (T.shock n)) ∧
  ∀ v, v ≠ T.root → 0 ≤ infiniteWealth M T h p c v

def lifetimeUtility (M : Economy H S) (T : EventTree M J) (h : H) (c : J → ℝ) : EReal :=
  ∑' n, (utilityWeight M T h n : EReal) * utility (M.gamma h) (c n)

structure AllocationPrices (H J : Type*) where
  price : J → ℝ
  consumption : H → J → ℝ

def CompetitiveEquilibrium (M : Economy H S) (T : EventTree M J)
    (z : AllocationPrices H J) : Prop :=
  (∀ n, 0 < z.price n) ∧
  Summable (fun n => z.price n * M.resources (T.shock n)) ∧
  (∀ n, ∑ h, z.consumption h n = M.resources (T.shock n)) ∧
  ∀ h, HouseholdFeasible M T h z.price (z.consumption h) ∧
    ∀ other, HouseholdFeasible M T h z.price other →
      lifetimeUtility M T h other ≤ lifetimeUtility M T h (z.consumption h)

def nodeQ (M : Economy H S) (T : EventTree M J)
    (z : AllocationPrices H J) (n : J) (h : H) : ℝ :=
  utilityWeight M T h n * Real.rpow (z.consumption h n) (-M.gamma h) / z.price n

def nodeWeights (M : Economy H S) (T : EventTree M J)
    (z : AllocationPrices H J) (n : J) : H → ℝ :=
  normalizedInverse (nodeQ M T z n)

def reducedState (M : Economy H S) (T : EventTree M J)
    (z : AllocationPrices H J) (n : J) : S × (H → ℝ) :=
  (T.shock n, nodeWeights M T z (T.parent n))

/-- Joint current-consumption/outgoing-weight observation. -/
def observation (M : Economy H S) (T : EventTree M J)
    (z : AllocationPrices H J) (n : J) : (H → ℝ) × (H → ℝ) :=
  (fun h => z.consumption h n, nodeWeights M T z n)

end Infinite
end Model
end MarkovEquilibrium
