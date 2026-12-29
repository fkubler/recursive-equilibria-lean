import MarkovEquilibrium.Sufficiency
import MarkovEquilibrium.Restriction

/-! Household demand at a fixed price. We use the necessary and sufficient
first-order conditions already proved on the infinite tree. No interchange of
an infinite utility sum with a change of scale is needed. -/
noncomputable section
namespace MarkovEquilibrium.Cloning
open Model Classical Compatibility Continuation PrimitiveBounds TreeProbability InfiniteAdjoint
variable {J : Type*}

def marginal (a : J → ℝ) (γ : ℝ) (p c : J → ℝ) (n : J) :=
  a n * (c n)^(-γ) / p n

def wealth (T : RootedTree J) (p c e : J → ℝ) (v : J) :=
  ∑' n, if T.Ancestor v n then p n * (c n - e n) else 0

structure Demand (T : RootedTree J) (a : J → ℝ) (γ : ℝ) (e y p c : J → ℝ) : Prop where
  pos : ∀ n, 0 < c n
  cost : Summable (fun n => p n * c n)
  net : Summable (fun n => p n * (c n - e n))
  budget : (∑' n, p n * c n) = ∑' n, p n * y n
  floor : ∀ n, 0 ≤ wealth T p c e n
  mono : ∀ n, n ≠ T.root → marginal a γ p c n ≤ marginal a γ p c (T.parent n)
  comp : ∀ n, n ≠ T.root →
    (marginal a γ p c (T.parent n) - marginal a γ p c n) * wealth T p c e n = 0

namespace Demand
variable {T : RootedTree J} {a e y p c d : J → ℝ} {γ : ℝ}

theorem scale (hc : Demand T a γ e y p c) {r : ℝ} (hr : 0 < r) :
    Demand T a γ (fun n => r*e n) (fun n => r*y n) p (fun n => r*c n) := by
  have hq : ∀ n, marginal a γ p (fun j => r*c j) n =
      r^(-γ) * marginal a γ p c n := by
    intro n
    simp only [marginal,Real.mul_rpow hr.le (hc.pos n).le]
    ring
  have hw : ∀ n, wealth T p (fun j => r*c j) (fun j => r*e j) n =
      r * wealth T p c e n := by
    intro n
    unfold wealth
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    split_ifs <;> ring
  refine ⟨fun n => mul_pos hr (hc.pos n), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hc.cost.mul_left r).congr (fun n => by ring)
  · exact (hc.net.mul_left r).congr (fun n => by ring)
  · simp_rw [mul_left_comm (p _) r, tsum_mul_left, hc.budget]
  · intro n
    rw [hw]
    exact mul_nonneg hr.le (hc.floor n)
  · intro n hn
    rw [hq,hq]
    exact mul_le_mul_of_nonneg_left (hc.mono n hn) (Real.rpow_pos_of_pos hr _).le
  · intro n hn
    rw [hq,hq,hw,←mul_sub]
    linear_combination (r^(-γ)*r) * hc.comp n hn

theorem scale_iff {r : ℝ} (hr : 0 < r) :
    Demand T a γ (fun n => r*e n) (fun n => r*y n) p (fun n => r*c n) ↔
      Demand T a γ e y p c := by
  refine ⟨fun h => ?_, fun h => h.scale hr⟩
  simpa only [inv_mul_cancel_left₀ hr.ne'] using h.scale (inv_pos.mpr hr)

theorem support (hc : Demand T a γ e y p c) (hd : Demand T a γ e y p d)
    (ha : ∀ n, 0 < a n) (hp : ∀ n, 0 < p n) (hroot : ∀ n, T.Ancestor T.root n) :
    let D := fun n => p n * (d n - c n)
    Summable (fun n => marginal a γ p c n * D n) ∧
      (∑' n, marginal a γ p c n * D n) ≤ 0 := by
  let D := fun n => p n * (d n - c n)
  have hD : Summable D := by simpa only [D,mul_sub] using hd.cost.sub hc.cost
  have hb : ∑' n, D n = 0 := by
    simp only [D,mul_sub]
    rw [hd.cost.tsum_sub hc.cost, hd.budget, hc.budget, sub_self]
  have hq : ∀ n, 0 < marginal a γ p c n :=
    fun n => div_pos (mul_pos (ha n) (Real.rpow_pos_of_pos (hc.pos n) _)) (hp n)
  have hs := PaperCE.local_weighted_inequality T _ D hq hc.mono hD (fun n hn => ?_) T.root
  · simp only [hroot, if_true, hb, mul_zero] at hs
    exact hs
  · have hw : (∑' k, if T.Ancestor n k then D k else 0) =
        wealth T p d e n - wealth T p c e n := by
      unfold wealth
      rw [← (masked_summable T _ hd.net n).tsum_sub (masked_summable T _ hc.net n)]
      apply tsum_congr
      intro k
      dsimp [D]
      split_ifs <;> ring
    rw [hw,mul_sub,hc.comp n hn,sub_zero]
    exact mul_nonneg (sub_nonneg.mpr (hc.mono n hn)) (hd.floor n)

theorem unique (hc : Demand T a γ e y p c) (hd : Demand T a γ e y p d)
    (ha : ∀ n, 0 < a n) (hp : ∀ n, 0 < p n) (hg : 0 < γ)
    (hroot : ∀ n, T.Ancestor T.root n) : c = d := by
  obtain ⟨h₁,j₁⟩ := hc.support hd ha hp hroot
  obtain ⟨h₂,j₂⟩ := hd.support hc ha hp hroot
  let F := fun n => marginal a γ p c n * (p n * (d n-c n)) +
    marginal a γ p d n * (p n * (c n-d n))
  have hs : Summable F := h₁.add h₂
  have hb : ∑' n, F n ≤ 0 := by
    unfold F
    rw [h₁.tsum_add h₂]
    exact add_nonpos j₁ j₂
  have ht : ∀ n, c n ≠ d n → 0 < F n := by
    intro n h
    have he : F n = a n * ((c n)^(-γ)-(d n)^(-γ)) * (d n-c n) := by
      unfold F marginal
      field_simp [(hp n).ne']
      ring
    rw [he]
    rcases lt_or_gt_of_ne h with h | h
    · exact mul_pos (mul_pos (ha n)
        (sub_pos.mpr (Real.rpow_lt_rpow_of_neg (hc.pos n) h (neg_neg_of_pos hg))))
          (sub_pos.mpr h)
    · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (ha n)
        (sub_neg.mpr (Real.rpow_lt_rpow_of_neg (hd.pos n) h (neg_neg_of_pos hg))))
          (sub_neg.mpr h)
  have hnn : ∀ n, 0 ≤ F n := by
    intro n
    by_cases h : c n = d n
    · simp [F,h]
    · exact (ht n h).le
  funext n
  by_contra hn
  have hl : F n ≤ ∑' j, F j := hs.le_tsum n (fun m _ => hnn m)
  exact (not_le_of_gt (ht n hn)) (hl.trans hb)
end Demand

variable {H S : Type*} [Fintype H] [Fintype S] [Countable J]
variable (M : Economy H S) (T : EventTree M J)

def Demands (z : AllocationPrices H J) (h : H) :=
  Demand T.toRootedTree (utilityWeight M T h) (M.gamma h)
    (fun n => M.floor h (T.shock n)) (fun n => M.endowment h (T.shock n))
    z.price (z.consumption h)

theorem demands_of_ce {z : AllocationPrices H J}
    (hz : PaperCE.Equilibrium M T z) (h : H) : Demands M T z h := by
  have he := (PaperCE.equilibrium_iff M T).mp hz
  have hi := Restriction.ce_innerConfiguration M T he
  refine ⟨hi.consumption_pos h, PaperCE.value_sum hi h, inner_surplus_summable hi h,
    ce_budget_binding M T he h, hi.wealth_nonneg h, inner_nodeQ_antitone hi h, ?_⟩
  intro n hn
  simpa only [incomingQ, if_neg hn] using hi.complementarity h n

theorem ce_of_demands {z : AllocationPrices H J}
    (hp : ∀ n, 0 < z.price n)
    (hpv : Summable fun n => z.price n * M.resources (T.shock n))
    (hc : ∀ n, ∑ h, z.consumption h n = M.resources (T.shock n))
    (hd : ∀ h, Demands M T z h) : PaperCE.Equilibrium M T z := by
  apply PaperCE.equilibrium_of_balanced_inner (μ := nodeQ M T z T.root) _ (fun h => (hd h).budget)
  refine ⟨?_,hp,fun h => (hd h).pos,hc,hpv,fun h => (hd h).floor,?_,?_⟩
  · intro h
    exact div_pos (mul_pos (utilityWeight_pos M T h _) (Real.rpow_pos_of_pos
      ((hd h).pos _) _)) (hp _)
  · intro h n
    by_cases hn : n = T.root
    · simp [incomingQ,hn]
    · rw [incomingQ,if_neg hn]
      exact (hd h).mono n hn
  · intro h n
    by_cases hn : n = T.root
    · simp [incomingQ,hn]
    · rw [incomingQ,if_neg hn]
      exact (hd h).comp n hn
end MarkovEquilibrium.Cloning
