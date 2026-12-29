import MarkovEquilibrium.Revision.BranchBounds
import MarkovEquilibrium.Revision.BranchRead

/-! The estimates at the root. Both (29) and (30) are valid before any
choice of price normalization. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Branches
open Model FinitePrimitives Branch
set_option maxHeartbeats 1000000
variable [P : Data] {r : Root} {z : Stream}
local notation "M" => (econ r)
local notation "T" => (events r)

def maxAt (x : Triple) :=
  Finset.univ.sup' Finset.univ_nonempty (fun h => totalΓ h * (x h)^P.γ)

lemma maxAt_ge (x : Triple) (k : I) : totalΓ k * (x k)^P.γ ≤ maxAt x :=
  Finset.le_sup' (fun h => totalΓ h * (x h)^P.γ) (Finset.mem_univ k)

/-- Equation (30), using the same two post-root wealths as on the
infinite tree, via read_wealth_start. -/
theorem root_budget (hz : PaperCE.Equilibrium M T z) (h : I) :
    z.price origin * (rootC z h - 1) =
      (∑ k, G (readBranch z) k)/3 - G (readBranch z) h := by
  have he := net_budget hz h
  rw [net_eq (lemma8_restriction hz)] at he
  linarith only [he]

theorem lemma7_i (hz : PaperCE.Equilibrium M T z) (i : Bool) (h : I) :
    infiniteWealth M T h z.price (z.consumption h) (path i 0) ≤ initial r z h * Γ i h := by
  rw [← read_wealth_start hz i h]
  exact (lemma7_branch (lemma8_restriction hz i) h).2

theorem lemma7_ii (hz : PaperCE.Equilibrium M T z) (h : I) :
    |rootC z h - 1| ≤ 2 / (3 * r.κ) * maxAt (rootC z) := by
  have hp := hz.positive origin
  have hm (k : I) : initial r z k * totalΓ k ≤
      z.price origin / r.κ * maxAt (rootC z) := by
    rw [initial_eq hz]
    calc
      _ = z.price origin / r.κ * (totalΓ k * (rootC z k)^P.γ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (maxAt_ge _ _) (div_pos hp r.pos).le
  have he : z.price origin * |rootC z h - 1| = |net (readBranch z) h| := by
    have h₀ := eq_neg_of_add_eq_zero_left (net_budget hz h)
    rw [← abs_of_pos hp,← abs_mul,h₀,abs_neg]
  apply le_of_mul_le_mul_left _ hp
  rw [he]
  exact (net_bound (lemma8_restriction hz) hm h).trans_eq (by ring)

/-- Lemma 7. The maximum in (29) is over all three households. -/
theorem lemma7 (hz : PaperCE.Equilibrium M T z) :
    (∀ h i, infiniteWealth M T h z.price (z.consumption h) (path i 0) ≤
      initial r z h * Γ i h) ∧
    (∀ h, |z.consumption h origin - (econ r).endowment h 0| ≤
      2 / (3 * r.κ) * maxAt (rootC z)) := by
  refine ⟨fun h i => lemma7_i hz i h,?_⟩
  intro h
  rw [ω_origin]
  exact lemma7_ii hz h

def maxΓ := Finset.univ.sup' Finset.univ_nonempty totalΓ

lemma root_simplex (hz : PaperCE.Equilibrium M T z) : simplex (rootC z) :=
  ⟨(hz.clears origin).trans (E_origin r),fun h => hz.consumption_pos h origin⟩

lemma maxAt_le {x : Triple} (hx : simplex x) : maxAt x ≤ maxΓ * (3:ℝ)^P.γ := by
  apply Finset.sup'_le
  intro h _
  have hu : x h ≤ 3 := by
    rw [← hx.1]
    exact Finset.single_le_sum (f := x) (fun k _ => (hx.2 k).le) (Finset.mem_univ h)
  have hm : totalΓ h ≤ maxΓ := Finset.le_sup' totalΓ (Finset.mem_univ h)
  exact mul_le_mul hm (Real.rpow_le_rpow (hx.2 h).le hu risk_pos.le)
    (Real.rpow_nonneg (hx.2 h).le _) ((totalΓ_nn h).trans hm)

/-- Equation (96) gives a common, primitive bound for all equilibria. -/
theorem root_estimate (hz : PaperCE.Equilibrium M T z) (h : I) :
    |rootC z h - 1| ≤ (2/3 * maxΓ * (3:ℝ)^P.γ)/r.κ := by
  apply (lemma7_ii hz h).trans
  have hp := r.pos
  calc
    _ ≤ 2 / (3 * r.κ) * (maxΓ * (3:ℝ)^P.γ) :=
      mul_le_mul_of_nonneg_left (maxAt_le (root_simplex hz)) (by positivity)
    _ = _ := by ring

lemma root_near {δ : ℝ} (hd : 0 < δ) (hz : PaperCE.Equilibrium M T z)
    (hr : (2/3 * maxΓ * (3:ℝ)^P.γ)/δ ≤ r.κ) :
    rootC z ∈ Metric.closedBall (1:Triple) δ := by
  rw [Metric.mem_closedBall,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hd.le).mpr
  intro h
  rw [Real.norm_eq_abs]
  exact (root_estimate hz h).trans ((div_le_iff₀ r.pos).mpr
    ((div_le_iff₀ hd).mp hr |>.trans_eq (mul_comm _ _)))

end MarkovEquilibrium.Revision.Branches
