import MarkovEquilibrium.FiniteContinuity
import MarkovEquilibrium.CES
import MarkovEquilibrium.CESMonotone
import MarkovEquilibrium.FiniteSelection

/-!
# Aggregate finite-market uniqueness from CRRA primitives

This module assembles the actual finite KKT demand into consistent free/CES
partitions. No active-set path partition is assumed.
-/

noncomputable section
open scoped BigOperators Topology
open Set Finset
attribute [local instance] Classical.propDecidable

namespace MarkovEquilibrium.FinitePrimitives
open Model

variable {H N : Type*} [Fintype H] [Fintype N]

def branchBlock (M : FiniteEconomy H N) (b : DemandBranch M) (h : H) (n : N) : Finset N :=
  match b h n with
  | none => ∅
  | some B => B.val

def BranchConsistent (M : FiniteEconomy H N) (b : DemandBranch M) : Prop :=
  ∀ h n k, k ∈ branchBlock M b h n → branchBlock M b h k = branchBlock M b h n

def ConsistentBranch (M : FiniteEconomy H N) := {b : DemandBranch M // BranchConsistent M b}

instance (M : FiniteEconomy H N) : Fintype (ConsistentBranch M) := by
  classical
  unfold ConsistentBranch
  infer_instance

theorem q_level_has_positive_floor (M : FiniteEconomy H N)
    (p : PriceDomain N) (c nu : H → N → ℝ) (hc : FiniteKKT M p.val c nu)
    (h : H) (n : N) (hfree : effectiveQ M nu h n ≠ M.mu h) :
    ∃ k ∈ Finset.univ.filter (fun k => effectiveQ M nu h k = effectiveQ M nu h n),
      0 < M.floor h k := by
  let B := Finset.univ.filter (fun k => effectiveQ M nu h k = effectiveQ M nu h n)
  have hn : n ∈ B := by simp [B]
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

def kktBranch (M : FiniteEconomy H N)
    (p : PriceDomain N) (c nu : H → N → ℝ) (hc : FiniteKKT M p.val c nu) : DemandBranch M :=
  fun h n => if hf : effectiveQ M nu h n = M.mu h then none else
    some ⟨Finset.univ.filter (fun k => effectiveQ M nu h k = effectiveQ M nu h n),
      by simp, q_level_has_positive_floor M p c nu hc h n hf⟩

theorem kktBranch_block (M : FiniteEconomy H N)
    (p : PriceDomain N) (c nu : H → N → ℝ) (hc : FiniteKKT M p.val c nu) (h : H) (n : N) :
    branchBlock M (kktBranch M p c nu hc) h n =
      if effectiveQ M nu h n = M.mu h then ∅ else
        Finset.univ.filter (fun k => effectiveQ M nu h k = effectiveQ M nu h n) := by
  unfold branchBlock kktBranch
  split_ifs <;> rfl

theorem kktBranch_consistent (M : FiniteEconomy H N)
    (p : PriceDomain N) (c nu : H → N → ℝ) (hc : FiniteKKT M p.val c nu) :
    BranchConsistent M (kktBranch M p c nu hc) := by
  intro h n k hk
  rw [kktBranch_block] at hk
  split_ifs at hk with hn
  · exact False.elim (Finset.not_mem_empty k hk)
  · have he := (Finset.mem_filter.mp hk).2
    simp only [kktBranch_block, he]

theorem kktBranch_demand (M : FiniteEconomy H N)
    (p : PriceDomain N) (c nu : H → N → ℝ) (hc : FiniteKKT M p.val c nu) :
    branchDemand M (kktBranch M p c nu hc) p = c := by
  funext h n
  unfold branchDemand kktBranch
  split_ifs with hf
  · exact (finiteKKT_demand_free_formula M p.val c nu hc h n hf).symm
  · exact (finiteKKT_demand_block_formula M p.val c nu hc h n hf).symm

theorem finiteKKT_exists_consistent_branch (M : FiniteEconomy H N)
    (p : PriceDomain N) (c nu : H → N → ℝ) (hc : FiniteKKT M p.val c nu) :
    ∃ b : ConsistentBranch M, branchDemand M b.val p = c :=
  ⟨⟨kktBranch M p c nu hc, kktBranch_consistent M p c nu hc⟩,
    kktBranch_demand M p c nu hc⟩

theorem mem_branchBlock_of_ne_empty (M : FiniteEconomy H N) (b : DemandBranch M)
    (h : H) (n : N) (hne : branchBlock M b h n ≠ ∅) : n ∈ branchBlock M b h n := by
  unfold branchBlock at *
  cases he : b h n with
  | none => simp [he] at hne
  | some B => simpa [he] using B.property.1

theorem branchBlock_fiber (M : FiniteEconomy H N) (b : ConsistentBranch M)
    (h : H) (B : Finset N) (hB : B ≠ ∅) (n : N) (hn : branchBlock M b.val h n = B) :
    Finset.univ.filter (fun k => branchBlock M b.val h k = B) = B := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hk
    rw [← hk]
    exact mem_branchBlock_of_ne_empty M b.val h k (hk ▸ hB)
  · intro hk
    rw [← hn] at hk
    exact (b.property h n k hk).trans hn

theorem branchDemand_bound (M : FiniteEconomy H N) (b : DemandBranch M)
    (h : H) (n : N) (B : Finset N) (hB : B ≠ ∅)
    (hn : branchBlock M b h n = B) (p : PriceDomain N) :
    branchDemand M b p h n = cesDemandOnBlock M h p.val B n := by
  unfold branchBlock at hn
  unfold branchDemand coordinateDemand
  cases he : b h n with
  | none => simp [he] at hn; exact False.elim (hB hn.symm)
  | some C =>
    simp only [he] at hn ⊢
    rw [hn]

theorem branchDemand_free (M : FiniteEconomy H N) (b : DemandBranch M)
    (h : H) (n : N) (hn : branchBlock M b h n = ∅) (p : PriceDomain N) :
    branchDemand M b p h n = Real.rpow (M.a h n) (1 / M.gamma h) *
      Real.rpow (p.val n) (-(1 / M.gamma h)) * Real.rpow (M.mu h) (-(1 / M.gamma h)) := by
  unfold branchBlock at hn
  unfold branchDemand coordinateDemand
  cases he : b h n with
  | none => simp [he]
  | some C =>
    simp only [he] at hn
    have hmem := C.property.1
    rw [hn] at hmem
    exact False.elim (Finset.not_mem_empty n hmem)

theorem sum_by_branchBlock (M : FiniteEconomy H N) (b : DemandBranch M)
    (h : H) (f : N → ℝ) :
    (∑ B : Finset N, ∑ n ∈ Finset.univ.filter (fun n => branchBlock M b h n = B), f n) =
      ∑ n, f n := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  simp

theorem square_rpow_transform {x sigma : ℝ} (hx : 0 < x) :
    x * Real.rpow (x ^ 2) (-sigma) = Real.rpow x (1 - 2 * sigma) := by
  change x * (x ^ 2 : ℝ) ^ (-sigma) = x ^ (1 - 2 * sigma)
  rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
  rw [show 1 - 2 * sigma = 1 + (2 : ℝ) * (-sigma) by ring,
    Real.rpow_add hx, Real.rpow_one]

theorem freeResidual_pair_nonneg {sigma a e mu x y : ℝ}
    (hsigma : 1 / 2 ≤ sigma) (ha : 0 < a) (he : 0 ≤ e) (hmu : 0 < mu)
    (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (x - y) *
      (x * (e - Real.rpow a sigma * Real.rpow (x ^ 2) (-sigma) * Real.rpow mu (-sigma)) -
        y * (e - Real.rpow a sigma * Real.rpow (y ^ 2) (-sigma) * Real.rpow mu (-sigma))) := by
  let K := Real.rpow a sigma * Real.rpow mu (-sigma)
  have hK : 0 ≤ K := (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hmu _)).le
  have hexp : 1 - 2 * sigma ≤ 0 := by linarith
  have heq : ∀ z : ℝ, 0 < z →
      z * (e - Real.rpow a sigma * Real.rpow (z ^ 2) (-sigma) * Real.rpow mu (-sigma)) =
        e * z - K * Real.rpow z (1 - 2 * sigma) := by
    intro z hz
    rw [← square_rpow_transform hz]
    dsimp [K]
    ring
  rw [heq x hx, heq y hy]
  rcases le_total x y with hxy | hyx
  · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
    have hpow := Real.rpow_le_rpow_of_nonpos hx hxy hexp
    have hp := mul_le_mul_of_nonneg_left hpow hK
    have hlin := mul_le_mul_of_nonneg_left hxy he
    change K * Real.rpow y (1 - 2 * sigma) ≤ K * Real.rpow x (1 - 2 * sigma) at hp
    linarith
  · apply mul_nonneg (sub_nonneg.mpr hyx)
    have hpow := Real.rpow_le_rpow_of_nonpos hy hyx hexp
    have hp := mul_le_mul_of_nonneg_left hpow hK
    have hlin := mul_le_mul_of_nonneg_left hyx he
    change K * Real.rpow x (1 - 2 * sigma) ≤ K * Real.rpow y (1 - 2 * sigma) at hp
    linarith

def squarePrice (x : PriceDomain N) : PriceDomain N :=
  ⟨fun n => (x.val n) ^ 2, fun n => sq_pos_of_pos (x.property n)⟩

theorem squarePrice_continuous : Continuous (squarePrice (N := N)) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun n => ((continuous_apply n).comp continuous_subtype_val).pow 2

def householdResidual (M : FiniteEconomy H N) (D : PriceDomain N → H → N → ℝ)
    (x : PriceDomain N) (h : H) (n : N) : ℝ :=
  x.val n * (M.floor h n - D (squarePrice x) h n)

theorem householdResidual_continuous (M : FiniteEconomy H N)
    (D : PriceDomain N → H → N → ℝ) (hD : Continuous D) (h : H) (n : N) :
    Continuous (fun x => householdResidual M D x h n) := by
  apply ((continuous_apply n).comp continuous_subtype_val).mul
  exact continuous_const.sub (((continuous_apply n).comp ((continuous_apply h).comp hD)).comp
    squarePrice_continuous)

theorem ces_subtype_eq (M : FiniteEconomy H N) (h : H) (B : Finset N)
    (p : N → ℝ) (n : B) :
    CES.demand (1 / M.gamma h) (fun k : B => (M.a h k.val) ^ (1 / M.gamma h))
      (fun k : B => M.floor h k.val) (fun k : B => p k.val) n =
      cesDemandOnBlock M h p B n.val := by
  unfold CES.demand CES.income CES.denominator cesDemandOnBlock
  dsimp only
  rw [Finset.sum_coe_sort B (fun k => p k * M.floor h k),
    Finset.sum_coe_sort B (fun k => (M.a h k) ^ (1 / M.gamma h) * (p k) ^ (1 - 1 / M.gamma h))]
  rfl

theorem branchBlock_positive_floor (M : FiniteEconomy H N) (b : DemandBranch M)
    (h : H) (n : N) (B : Finset N) (hB : B ≠ ∅)
    (hn : branchBlock M b h n = B) : ∃ k ∈ B, 0 < M.floor h k := by
  unfold branchBlock at hn
  cases he : b h n with
  | none => simp [he] at hn; exact False.elim (hB hn.symm)
  | some C =>
    simp only [he] at hn
    exact hn ▸ C.property.2

theorem consistent_branch_energy (M : FiniteEconomy H N) (b : ConsistentBranch M)
    (h : H) (hgamma : M.gamma h ≤ 2) (x y : PriceDomain N) :
    0 ≤ ∑ n, (x.val n - y.val n) *
      (householdResidual M (branchDemand M b.val) x h n -
        householdResidual M (branchDemand M b.val) y h n) := by
  rw [← sum_by_branchBlock M b.val h]
  apply Finset.sum_nonneg
  intro B _
  by_cases hf : (Finset.univ.filter (fun n => branchBlock M b.val h n = B)).Nonempty
  · obtain ⟨n, hn⟩ := hf
    have hnb : branchBlock M b.val h n = B := (Finset.mem_filter.mp hn).2
    by_cases hB : B = ∅
    · rw [hB] at hn hnb ⊢
      apply Finset.sum_nonneg
      intro k hk
      have hkf := (Finset.mem_filter.mp hk).2
      unfold householdResidual
      rw [branchDemand_free M b.val h k hkf, branchDemand_free M b.val h k hkf]
      exact freeResidual_pair_nonneg (FiniteMarket.inverse_gamma_ge_half (M.gamma_pos h) hgamma)
        (M.a_pos h k) (M.floor_nonneg h k) (M.mu_pos h) (x.property k) (y.property k)
    · have hfeq := branchBlock_fiber M b h B hB n hnb
      rw [hfeq]
      have heq : ∀ k ∈ B, branchBlock M b.val h k = B := by
        intro k hk
        exact (b.property h n k (hnb ▸ hk)).trans hnb
      have hepos : ∃ k : B, 0 < M.floor h k.val := by
        obtain ⟨k, hk, he⟩ := branchBlock_positive_floor M b.val h n B hB hnb
        exact ⟨⟨k, hk⟩, he⟩
      have he (p : PriceDomain N) (k : B) :
          householdResidual M (branchDemand M b.val) p h k.val =
          CES.boundResidual (1 / M.gamma h)
            (fun j : B => (M.a h j.val) ^ (1 / M.gamma h))
            (fun j : B => M.floor h j.val) (fun j : B => p.val j.val) k := by
        unfold householdResidual CES.boundResidual
        rw [branchDemand_bound M b.val h k.val B hB (heq k.val k.property)]
        rw [ces_subtype_eq M h B (fun n => (p.val n) ^ 2) k]
        rfl
      have hces := CES.boundResidual_monotone (1 / M.gamma h)
        (fun k : B => (M.a h k.val) ^ (1 / M.gamma h))
        (fun k : B => M.floor h k.val) (fun k : B => x.val k.val) (fun k : B => y.val k.val)
        (FiniteMarket.inverse_gamma_ge_half (M.gamma_pos h) hgamma)
        (fun k => Real.rpow_pos_of_pos (M.a_pos h k.val) _)
        (fun k => M.floor_nonneg h k.val) hepos
        (fun k => x.property k.val) (fun k => y.property k.val)
      simp_rw [← he] at hces
      rw [Finset.sum_coe_sort B (fun n => (x.val n - y.val n) *
        (householdResidual M (branchDemand M b.val) x h n -
          householdResidual M (branchDemand M b.val) y h n))] at hces
      exact hces
  · rw [Finset.not_nonempty_iff_eq_empty.mp hf]
    simp

def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clamp01_mem (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clamp01_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = t := by
  simp only [clamp01, min_eq_right ht.2, max_eq_right ht.1]

theorem clamp01_continuous : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

def sqrtSegment (x y : PriceDomain N) (t : ℝ) : PriceDomain N :=
  ⟨fun n => y.val n + clamp01 t * (x.val n - y.val n),
    CES.affine_positive x.val y.val x.property y.property (clamp01_mem t)⟩

theorem sqrtSegment_continuous (x y : PriceDomain N) : Continuous (sqrtSegment x y) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun _ => continuous_const.add (clamp01_continuous.mul continuous_const)

theorem sqrtSegment_zero (x y : PriceDomain N) : sqrtSegment x y 0 = y := by
  apply Subtype.ext
  funext n
  simp [sqrtSegment, clamp01]

theorem sqrtSegment_one (x y : PriceDomain N) : sqrtSegment x y 1 = x := by
  apply Subtype.ext
  funext n
  simp [sqrtSegment, clamp01]

def directionalResidual (M : FiniteEconomy H N) (D : PriceDomain N → H → N → ℝ)
    (x y : PriceDomain N) (h : H) (t : ℝ) : ℝ :=
  ∑ n, (x.val n - y.val n) * householdResidual M D (sqrtSegment x y t) h n

theorem directionalResidual_continuous (M : FiniteEconomy H N)
    (D : PriceDomain N → H → N → ℝ) (hD : Continuous D)
    (x y : PriceDomain N) (h : H) : Continuous (directionalResidual M D x y h) := by
  apply continuous_finset_sum
  intro n _
  exact continuous_const.mul ((householdResidual_continuous M D hD h n).comp
    (sqrtSegment_continuous x y))

theorem consistent_branch_direction_monotone (M : FiniteEconomy H N)
    (b : ConsistentBranch M) (h : H) (hgamma : M.gamma h ≤ 2) (x y : PriceDomain N) :
    MonotoneOn (directionalResidual M (branchDemand M b.val) x y h) (Icc (0 : ℝ) 1) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hst
  · exact le_rfl
  have henergy := consistent_branch_energy M b h hgamma (sqrtSegment x y t) (sqrtSegment x y s)
  have hcoord : ∀ n, (sqrtSegment x y t).val n - (sqrtSegment x y s).val n =
      (t - s) * (x.val n - y.val n) := by
    intro n
    simp only [sqrtSegment, clamp01_eq hs, clamp01_eq ht]
    ring
  have hmul : 0 ≤ (t - s) *
      (directionalResidual M (branchDemand M b.val) x y h t -
        directionalResidual M (branchDemand M b.val) x y h s) := by
    convert henergy using 1
    unfold directionalResidual
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [hcoord]
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul (sub_pos.mpr hst))

/-- The finite demand energy inequality is derived from CRRA and the tree KKT
conditions. Only pointwise existence of KKT witnesses for `D` is assumed. -/
theorem finiteKKT_household_energy (M : FiniteEconomy H N)
    (D : PriceDomain N → H → N → ℝ)
    (hex : ∀ p, ∃ nu, FiniteKKT M p.val (D p) nu)
    (h : H) (hgamma : M.gamma h ≤ 2) (x y : PriceDomain N) :
    0 ≤ ∑ n, (x.val n - y.val n) *
      (householdResidual M D x h n - householdResidual M D y h n) := by
  have hD := finiteKKT_demand_continuous M D hex
  let f := directionalResidual M D x y h
  let g := fun b : ConsistentBranch M => directionalResidual M (branchDemand M b.val) x y h
  have hselect : ∀ t ∈ Icc (0 : ℝ) 1, ∃ b : ConsistentBranch M, f t = g b t := by
    intro t _
    obtain ⟨nu, hnu⟩ := hex (squarePrice (sqrtSegment x y t))
    obtain ⟨b, hb⟩ := finiteKKT_exists_consistent_branch M (squarePrice (sqrtSegment x y t))
      (D (squarePrice (sqrtSegment x y t))) nu hnu
    refine ⟨b, ?_⟩
    unfold f g directionalResidual householdResidual
    rw [hb]
  have hm : MonotoneOn f (Icc (0 : ℝ) 1) := by
    apply FiniteSelection.monotoneOn_of_finite_selection
      (g := g)
      (directionalResidual_continuous M D hD x y h).continuousOn
    · intro b
      exact (directionalResidual_continuous M (branchDemand M b.val)
        (branchDemand_continuous M b.val) x y h).continuousOn
    · intro b
      exact consistent_branch_direction_monotone M b h hgamma x y
    · exact hselect
  have h01 := hm (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num) (by norm_num : (0 : ℝ) ≤ 1)
  dsimp [f, directionalResidual] at h01
  rw [sqrtSegment_zero, sqrtSegment_one] at h01
  simpa only [mul_sub, Finset.sum_sub_distrib] using sub_nonneg.mpr h01

def aggregateResidual (M : FiniteEconomy H N) (D : PriceDomain N → H → N → ℝ)
    (x : PriceDomain N) (n : N) : ℝ :=
  x.val n * (M.resources n - ∑ h, D (squarePrice x) h n)

theorem aggregateResidual_decomposition (M : FiniteEconomy H N)
    (D : PriceDomain N → H → N → ℝ) (x : PriceDomain N) (n : N) :
    aggregateResidual M D x n = (M.resources n - ∑ h, M.floor h n) * x.val n +
      ∑ h, householdResidual M D x h n := by
  unfold aggregateResidual householdResidual
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

/-- Global weighted strong monotonicity of actual aggregate KKT demand. -/
theorem finiteKKT_aggregate_energy (M : FiniteEconomy H N)
    (D : PriceDomain N → H → N → ℝ)
    (hex : ∀ p, ∃ nu, FiniteKKT M p.val (D p) nu)
    (hgamma : ∀ h, M.gamma h ≤ 2) (x y : PriceDomain N) :
    (∑ n, (M.resources n - ∑ h, M.floor h n) * (x.val n - y.val n) ^ 2) ≤
      ∑ n, (x.val n - y.val n) * (aggregateResidual M D x n - aggregateResidual M D y n) := by
  have hnonneg : 0 ≤ ∑ h, ∑ n, (x.val n - y.val n) *
      (householdResidual M D x h n - householdResidual M D y h n) :=
    Finset.sum_nonneg fun h _ => finiteKKT_household_energy M D hex h (hgamma h) x y
  have hid :
      (∑ n, (x.val n - y.val n) * (aggregateResidual M D x n - aggregateResidual M D y n)) =
      (∑ n, (M.resources n - ∑ h, M.floor h n) * (x.val n - y.val n) ^ 2) +
        ∑ h, ∑ n, (x.val n - y.val n) *
          (householdResidual M D x h n - householdResidual M D y h n) := by
    rw [Finset.sum_comm (f := fun h n => (x.val n - y.val n) *
      (householdResidual M D x h n - householdResidual M D y h n)), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [aggregateResidual_decomposition, aggregateResidual_decomposition]
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  rw [hid]
  linarith

/-- This is an existence premise only: every strictly positive price admits a
positive KKT allocation and multipliers for the primitive auxiliary problem. -/
def FiniteKKTExistence (M : FiniteEconomy H N) : Prop :=
  ∀ p : PriceDomain N, ∃ c nu, FiniteKKT M p.val c nu

/-- Clearing KKT solutions are unique for arbitrary household-specific
`0 < gamma_h ≤ 2`. No uniqueness, continuity, closedness or energy inequality is
assumed. The only additional premise is pointwise existence of finite KKT demand.
-/
theorem finiteKKT_clearing_unique (M : FiniteEconomy H N)
    (hex : FiniteKKTExistence M) (hgamma : ∀ h, M.gamma h ≤ 2)
    (p q : N → ℝ) (c d nu xi : H → N → ℝ)
    (hc : FiniteKKT M p c nu) (hd : FiniteKKT M q d xi)
    (hclearc : ∀ n, ∑ h, c h n = M.resources n)
    (hcleard : ∀ n, ∑ h, d h n = M.resources n) : p = q ∧ c = d := by
  let D : PriceDomain N → H → N → ℝ := fun r => Classical.choose (hex r)
  have hD : ∀ r, ∃ v, FiniteKKT M r.val (D r) v := fun r => Classical.choose_spec (hex r)
  let x : PriceDomain N := ⟨fun n => Real.sqrt (p n), fun n => Real.sqrt_pos.mpr (hc.1 n)⟩
  let y : PriceDomain N := ⟨fun n => Real.sqrt (q n), fun n => Real.sqrt_pos.mpr (hd.1 n)⟩
  have hxp : (squarePrice x).val = p := funext fun n => Real.sq_sqrt (hc.1 n).le
  have hyq : (squarePrice y).val = q := funext fun n => Real.sq_sqrt (hd.1 n).le
  have hcx : D (squarePrice x) = c := by
    obtain ⟨v, hv⟩ := hD (squarePrice x)
    rw [hxp] at hv
    exact finiteKKT_consumption_unique M p _ _ v nu hv hc
  have hdy : D (squarePrice y) = d := by
    obtain ⟨v, hv⟩ := hD (squarePrice y)
    rw [hyq] at hv
    exact finiteKKT_consumption_unique M q _ _ v xi hv hd
  have hrx : ∀ n, aggregateResidual M D x n = 0 := by
    intro n
    simp [aggregateResidual, hcx, hclearc]
  have hry : ∀ n, aggregateResidual M D y n = 0 := by
    intro n
    simp [aggregateResidual, hdy, hcleard]
  have henergy := finiteKKT_aggregate_energy M D hD hgamma x y
  simp only [hrx, hry, sub_self, mul_zero, Finset.sum_const_zero] at henergy
  have hterms : ∀ n, 0 ≤ (M.resources n - ∑ h, M.floor h n) * (x.val n - y.val n) ^ 2 :=
    fun n => mul_nonneg (M.slack_pos n).le (sq_nonneg _)
  have hzero := le_antisymm henergy (Finset.sum_nonneg fun n _ => hterms n)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun n _ => hterms n)).mp hzero
  have heqp : p = q := by
    funext n
    have hsq : (x.val n - y.val n) ^ 2 = 0 :=
      (mul_eq_zero.mp (hz n (Finset.mem_univ n))).resolve_left (M.slack_pos n).ne'
    have heq : x.val n = y.val n := sub_eq_zero.mp (pow_eq_zero hsq)
    calc
      p n = (x.val n) ^ 2 := (Real.sq_sqrt (hc.1 n).le).symm
      _ = (y.val n) ^ 2 := congrArg (fun a : ℝ => a ^ 2) heq
      _ = q n := Real.sq_sqrt (hd.1 n).le
  refine ⟨heqp, ?_⟩
  exact finiteKKT_consumption_unique M p c d nu xi hc (heqp.symm ▸ hd)

end MarkovEquilibrium.FinitePrimitives
