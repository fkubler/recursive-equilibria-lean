import MarkovEquilibrium.Tree

/-!
# Uniqueness derived from finite CRRA primitives

The multiplier inequalities below are used through their explicitly defined
finite KKT equations.  Neither demand uniqueness nor monotonicity is assumed.
-/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace MarkovEquilibrium.FinitePrimitives

open Model
open Compatibility

variable {H N : Type*} [Fintype H] [Fintype N]

theorem crra_stationarity_solve {a gamma p q c : ℝ}
    (ha : 0 < a) (hg : 0 < gamma) (hp : 0 < p) (hq : 0 < q) (hc : 0 < c)
    (he : a * Real.rpow c (-gamma) = p * q) :
    c = Real.rpow a (1 / gamma) * Real.rpow p (-(1 / gamma)) *
      Real.rpow q (-(1 / gamma)) := by
  change a * c ^ (-gamma) = p * q at he
  change c = a ^ (1 / gamma) * p ^ (-(1 / gamma)) * q ^ (-(1 / gamma))
  have hpow : c ^ (-gamma) = p * q / a := by
    apply (eq_div_iff ha.ne').mpr
    simpa only [mul_comm] using he
  have hform : c = (p * q / a) ^ ((-gamma)⁻¹) :=
    (Real.eq_rpow_inv hc.le (by positivity) (neg_ne_zero.mpr hg.ne')).mpr hpow
  rw [hform, Real.div_rpow (by positivity) ha.le,
    Real.mul_rpow hp.le hq.le]
  have hexp : (-gamma)⁻¹ = -(1 / gamma) := by simp
  rw [hexp, Real.rpow_neg ha.le]
  rw [div_inv_eq_mul]
  ring

def ancestorSum (T : RootedTree N) (v : N → ℝ) (n : N) : ℝ :=
  ∑ k, if T.Ancestor k n then v k else 0

theorem ancestorSum_root (T : RootedTree N) (v : N → ℝ) :
    ancestorSum T v T.root = v T.root := by
  simp [ancestorSum, ancestor_root_iff]

theorem ancestorSum_edge (T : RootedTree N) (v : N → ℝ) (n : N)
    (hn : n ≠ T.root) :
    ancestorSum T v n = v n + ancestorSum T v (T.parent n) := by
  classical
  have he : ∀ k, (if T.Ancestor k n then v k else 0) =
      (if k = n then v k else 0) +
        (if T.Ancestor k (T.parent n) then v k else 0) := by
    intro k
    rw [ancestor_edge T hn]
    by_cases hk : k = n
    · subst k
      simp [not_ancestor_parent T hn]
    · simp [hk]
  simp only [ancestorSum, he, Finset.sum_add_distrib]
  simp

def treeIncrement (T : RootedTree N) (boundary : ℝ) (q : N → ℝ) (n : N) : ℝ :=
  if n = T.root then boundary - q n else q (T.parent n) - q n

theorem ancestorSum_treeIncrement (T : RootedTree N) (boundary : ℝ) (q : N → ℝ)
    (n : N) : ancestorSum T (treeIncrement T boundary q) n = boundary - q n := by
  have hi : ∀ k n, T.depth n = k →
      ancestorSum T (treeIncrement T boundary q) n = boundary - q n := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro n hn
      by_cases hroot : n = T.root
      · subst n
        simp [ancestorSum_root, treeIncrement]
      · rw [ancestorSum_edge T _ n hroot]
        have hd := T.depth_parent n hroot
        rw [ih (T.depth (T.parent n)) (by omega) (T.parent n) rfl]
        simp [treeIncrement, hroot]
  exact hi _ n rfl

theorem effectiveQ_root (M : FiniteEconomy H N) (nu : H → N → ℝ) (h : H) :
    effectiveQ M nu h M.tree.root = M.mu h - nu h M.tree.root := by
  change M.mu h - ancestorSum M.tree (nu h) M.tree.root = _
  rw [ancestorSum_root]

theorem effectiveQ_edge (M : FiniteEconomy H N) (nu : H → N → ℝ) (h : H)
    (n : N) (hn : n ≠ M.tree.root) :
    effectiveQ M nu h n = effectiveQ M nu h (M.tree.parent n) - nu h n := by
  change M.mu h - ancestorSum M.tree (nu h) n =
    (M.mu h - ancestorSum M.tree (nu h) (M.tree.parent n)) - nu h n
  rw [ancestorSum_edge M.tree (nu h) n hn]
  ring

/-- Any transformation of the effective multipliers has increments supported
only at binding budgets. -/
theorem transformed_complementarity (M : FiniteEconomy H N)
    (p : N → ℝ) (c nu : H → N → ℝ) (hc : FiniteKKT M p c nu)
    (h : H) (f : ℝ → ℝ) (n : N) :
    treeIncrement M.tree (f (M.mu h)) (fun k => f (effectiveQ M nu h k)) n *
      finiteWealth M h p (c h) n = 0 := by
  rcases hc with ⟨_, _, _, _, _, _, hcomp⟩
  rcases mul_eq_zero.mp (hcomp h n) with hz | hz
  · by_cases hn : n = M.tree.root
    · subst n
      simp [treeIncrement, effectiveQ_root, hz]
    · simp [treeIncrement, hn, effectiveQ_edge M nu h n hn, hz]
  · rw [hz, mul_zero]

theorem transformed_budget_identity (M : FiniteEconomy H N)
    (p : N → ℝ) (c nu : H → N → ℝ) (hc : FiniteKKT M p c nu)
    (h : H) (f : ℝ → ℝ) :
    (∑ n, f (effectiveQ M nu h n) * (p n * (c h n - M.floor h n))) =
      f (M.mu h) * ∑ n, p n * (c h n - M.floor h n) := by
  classical
  let v := treeIncrement M.tree (f (M.mu h)) (fun k => f (effectiveQ M nu h k))
  have hz : (∑ n, ancestorSum M.tree v n * (p n * (c h n - M.floor h n))) = 0 := by
    simp only [ancestorSum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have he : ∀ k, (∑ n, (if M.tree.Ancestor k n then v k else 0) *
        (p n * (c h n - M.floor h n))) = v k * finiteWealth M h p (c h) k := by
      intro k
      simp only [finiteWealth, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      split_ifs <;> simp
    simp_rw [he]
    apply Finset.sum_eq_zero
    intro n _
    exact transformed_complementarity M p c nu hc h f n
  have hid : ∀ n, ancestorSum M.tree v n = f (M.mu h) - f (effectiveQ M nu h n) :=
    fun n => ancestorSum_treeIncrement M.tree _ _ n
  simp_rw [hid, sub_mul] at hz
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hz
  linarith

/-- The endogenous blocks can be the level sets of effective marginal values;
connectivity of a block is unnecessary. Every nonfree block exhausts its floor
income. This is derived from tree budgets and complementarity. -/
theorem q_level_budget (M : FiniteEconomy H N)
    (p : N → ℝ) (c nu : H → N → ℝ) (hc : FiniteKKT M p c nu)
    (h : H) (r : ℝ) (hr : r ≠ M.mu h) :
    (∑ n ∈ Finset.univ.filter (fun n => effectiveQ M nu h n = r), p n * c h n) =
    ∑ n ∈ Finset.univ.filter (fun n => effectiveQ M nu h n = r), p n * M.floor h n := by
  have hid := transformed_budget_identity M p c nu hc h (fun q => if q = r then 1 else 0)
  have hr' : M.mu h ≠ r := Ne.symm hr
  simp only [hr', ↓reduceIte, zero_mul] at hid
  simp only [Finset.sum_filter, mul_sub, ← Finset.sum_sub_distrib]
  have he : ∀ n, (if effectiveQ M nu h n = r then p n * c h n else 0) -
      (if effectiveQ M nu h n = r then p n * M.floor h n else 0) =
      (if effectiveQ M nu h n = r then 1 else 0) *
        (p n * (c h n - M.floor h n)) := by
    intro n
    split_ifs <;> ring
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [he]
  exact hid

theorem crra_expenditure_factor {a gamma p q c : ℝ}
    (ha : 0 < a) (hg : 0 < gamma) (hp : 0 < p) (hq : 0 < q) (hc : 0 < c)
    (he : a * Real.rpow c (-gamma) = p * q) :
    p * c = (Real.rpow a (1 / gamma) * Real.rpow p (1 - 1 / gamma)) *
      Real.rpow q (-(1 / gamma)) := by
  rw [crra_stationarity_solve ha hg hp hq hc he]
  have hr : p * p ^ (-(1 / gamma)) = p ^ (1 - 1 / gamma) := by
    rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]
  change p * (a ^ (1 / gamma) * p ^ (-(1 / gamma)) * q ^ (-(1 / gamma))) =
    (a ^ (1 / gamma) * p ^ (1 - 1 / gamma)) * q ^ (-(1 / gamma))
  rw [← hr]
  ring

theorem ces_block_from_common_marginal (M : FiniteEconomy H N)
    (h : H) (p c : N → ℝ) (B : Finset N) (r : ℝ)
    (hp : PositivePrice p) (hr : 0 < r) (hc : ∀ n ∈ B, 0 < c n)
    (hstationary : ∀ n ∈ B,
      M.a h n * Real.rpow (c n) (-M.gamma h) = p n * r)
    (hbudget : (∑ n ∈ B, p n * c n) = ∑ n ∈ B, p n * M.floor h n)
    (n : N) (hn : n ∈ B) : c n = cesDemandOnBlock M h p B n := by
  let Z := ∑ k ∈ B, Real.rpow (M.a h k) (1 / M.gamma h) *
    Real.rpow (p k) (1 - 1 / M.gamma h)
  have hZ : 0 < Z := by
    apply Finset.sum_pos
    · intro k hk
      exact mul_pos (Real.rpow_pos_of_pos (M.a_pos h k) _)
        (Real.rpow_pos_of_pos (hp k) _)
    · exact ⟨n, hn⟩
  have hfactor : ∀ k ∈ B, p k * c k =
      (Real.rpow (M.a h k) (1 / M.gamma h) * Real.rpow (p k) (1 - 1 / M.gamma h)) *
        Real.rpow r (-(1 / M.gamma h)) := by
    intro k hk
    exact crra_expenditure_factor (M.a_pos h k) (M.gamma_pos h) (hp k)
      hr (hc k hk) (hstationary k hk)
  have hinc : (∑ k ∈ B, p k * M.floor h k) = Z * Real.rpow r (-(1 / M.gamma h)) := by
    rw [← hbudget]
    dsimp [Z]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl hfactor
  rw [crra_stationarity_solve (M.a_pos h n) (M.gamma_pos h) (hp n)
    hr (hc n hn) (hstationary n hn)]
  unfold cesDemandOnBlock
  change _ = (∑ k ∈ B, p k * M.floor h k) * Real.rpow (M.a h n) (1 / M.gamma h) *
    Real.rpow (p n) (-(1 / M.gamma h)) / Z
  rw [hinc]
  field_simp
  <;> ring

theorem finiteKKT_demand_block_formula (M : FiniteEconomy H N)
    (p : N → ℝ) (c nu : H → N → ℝ) (hc : FiniteKKT M p c nu)
    (h : H) (n : N) (hbound : effectiveQ M nu h n ≠ M.mu h) :
    c h n = cesDemandOnBlock M h p
      (Finset.univ.filter (fun k => effectiveQ M nu h k = effectiveQ M nu h n)) n := by
  let B := Finset.univ.filter (fun k => effectiveQ M nu h k = effectiveQ M nu h n)
  have hmem : n ∈ B := by simp [B]
  apply ces_block_from_common_marginal M h p (c h) B (effectiveQ M nu h n)
    hc.1 (hc.2.2.2.2.1 h n) (fun k _ => hc.2.1 h k) _
    (q_level_budget M p c nu hc h _ hbound) n hmem
  intro k hk
  have he : effectiveQ M nu h k = effectiveQ M nu h n := (Finset.mem_filter.mp hk).2
  simpa only [he] using hc.2.2.2.2.2.1 h k

theorem finiteKKT_demand_free_formula (M : FiniteEconomy H N)
    (p : N → ℝ) (c nu : H → N → ℝ) (hc : FiniteKKT M p c nu)
    (h : H) (n : N) (hfree : effectiveQ M nu h n = M.mu h) :
    c h n = Real.rpow (M.a h n) (1 / M.gamma h) *
      Real.rpow (p n) (-(1 / M.gamma h)) * Real.rpow (M.mu h) (-(1 / M.gamma h)) := by
  apply crra_stationarity_solve (M.a_pos h n) (M.gamma_pos h) (hc.1 n)
    (M.mu_pos h) (hc.2.1 h n)
  simpa only [hfree] using hc.2.2.2.2.2.1 h n

theorem crra_marginal_pair_nonpos {a gamma c d : ℝ}
    (ha : 0 < a) (hg : 0 < gamma) (hc : 0 < c) (hd : 0 < d) :
    (a * Real.rpow c (-gamma) - a * Real.rpow d (-gamma)) * (c - d) ≤ 0 := by
  rcases lt_trichotomy c d with h | h | h
  · have hm := mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_neg hc h (neg_neg_of_pos hg)) ha
    exact le_of_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hm) (sub_neg.mpr h))
  · simp [h]
  · have hm := mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_neg hd h (neg_neg_of_pos hg)) ha
    exact le_of_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hm) (sub_pos.mpr h))

theorem crra_marginal_pair_eq_zero_iff {a gamma c d : ℝ}
    (ha : 0 < a) (hg : 0 < gamma) (hc : 0 < c) (hd : 0 < d) :
    (a * Real.rpow c (-gamma) - a * Real.rpow d (-gamma)) * (c - d) = 0 ↔
      c = d := by
  constructor
  · intro hz
    rcases lt_trichotomy c d with h | h | h
    · have hm := mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow_of_neg hc h (neg_neg_of_pos hg)) ha
      have := mul_neg_of_pos_of_neg (sub_pos.mpr hm) (sub_neg.mpr h)
      exact False.elim ((ne_of_lt this) hz)
    · exact h
    · have hm := mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow_of_neg hd h (neg_neg_of_pos hg)) ha
      have := mul_neg_of_neg_of_pos (sub_neg.mpr hm) (sub_pos.mpr h)
      exact False.elim ((ne_of_lt this) hz)
  · rintro rfl
    simp

/-- The exact finite adjoint identity connecting ancestor multipliers and
subtree budgets. It uses the actual tree relation from the model. -/
theorem multiplier_budget_pairing (M : FiniteEconomy H N) (h : H)
    (p c d : N → ℝ) (nu : H → N → ℝ) :
    (∑ n, (∑ v, if M.tree.Ancestor v n then nu h v else 0) *
      (p n * (c n - d n))) =
    ∑ v, nu h v * (finiteWealth M h p c v - finiteWealth M h p d v) := by
  classical
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp only [finiteWealth, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> ring

/-- Two positive KKT solutions at a fixed price coincide.  Risk aversions may
differ across households and need only be strictly positive. -/
theorem finiteKKT_consumption_unique (M : FiniteEconomy H N)
    (p : N → ℝ) (c d nu xi : H → N → ℝ)
    (hc : FiniteKKT M p c nu) (hd : FiniteKKT M p d xi) : c = d := by
  classical
  rcases hc with ⟨hp, hcpos, hcfeas, hnupos, hqc, hfc, hcc⟩
  rcases hd with ⟨_, hdpos, hdfeas, hxipos, hqd, hfd, hdc⟩
  funext h
  have hpair :
      (∑ n, (M.a h n * Real.rpow (c h n) (-M.gamma h) -
        M.a h n * Real.rpow (d h n) (-M.gamma h)) * (c h n - d h n)) =
      ∑ v, (xi h v - nu h v) *
        (finiteWealth M h p (c h) v - finiteWealth M h p (d h) v) := by
    simp_rw [hfc, hfd]
    have hqdiff : ∀ n, p n * effectiveQ M nu h n - p n * effectiveQ M xi h n =
        p n * ((∑ v, if M.tree.Ancestor v n then xi h v else 0) -
          ∑ v, if M.tree.Ancestor v n then nu h v else 0) := by
      intro n
      simp only [effectiveQ]
      ring
    simp_rw [hqdiff]
    calc
      _ = (∑ n, (∑ v, if M.tree.Ancestor v n then xi h v else 0) *
            (p n * (c h n - d h n))) -
          ∑ n, (∑ v, if M.tree.Ancestor v n then nu h v else 0) *
            (p n * (c h n - d h n)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro n _
        ring
      _ = _ := by
        rw [multiplier_budget_pairing, multiplier_budget_pairing,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro v _
        ring
  have hnonneg : 0 ≤ ∑ n,
      (M.a h n * Real.rpow (c h n) (-M.gamma h) -
        M.a h n * Real.rpow (d h n) (-M.gamma h)) * (c h n - d h n) := by
    rw [hpair]
    apply Finset.sum_nonneg
    intro v _
    have h1 := mul_nonneg (hxipos h v) ((hcfeas h).2 v)
    have h2 := mul_nonneg (hnupos h v) ((hdfeas h).2 v)
    have h3 := hcc h v
    have h4 := hdc h v
    nlinarith
  have hnonpos : ∀ n,
      (M.a h n * Real.rpow (c h n) (-M.gamma h) -
        M.a h n * Real.rpow (d h n) (-M.gamma h)) * (c h n - d h n) ≤ 0 := by
    intro n
    exact crra_marginal_pair_nonpos (M.a_pos h n) (M.gamma_pos h)
      (hcpos h n) (hdpos h n)
  have hzero := le_antisymm (Finset.sum_nonpos fun n _ => hnonpos n) hnonneg
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun n _ => hnonpos n)).mp hzero
  funext n
  exact (crra_marginal_pair_eq_zero_iff (M.a_pos h n) (M.gamma_pos h)
    (hcpos h n) (hdpos h n)).mp (hz n (Finset.mem_univ n))

end MarkovEquilibrium.FinitePrimitives
