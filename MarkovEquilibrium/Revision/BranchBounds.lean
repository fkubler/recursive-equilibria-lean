import MarkovEquilibrium.Revision.BranchData

/-!
# The surplus bounds in Lemma 7

Complementarity gives a convenient exact expression for wealth at the
first date. The finite transformed-budget identity cancels all corrections
for binding constraints when one sums marginal utility times net consumption.
-/
noncomputable section
namespace MarkovEquilibrium.Revision.Branches
open Model FinitePrimitives Branch
set_option maxHeartbeats 1000000
variable [P : Data]

def surplus (a : ℝ) := (fun c : ℝ => c ^ (-P.γ) * (c-a)) '' Set.Ioi 0
def gbar (a : ℝ) : ℝ := sSup (surplus a)

/-- The supremum is finite for each strictly positive floor. -/
lemma surplus_bdd {a : ℝ} (ha : 0 < a) : BddAbove (surplus a) := by
  refine ⟨a^(1-P.γ),?_⟩
  rintro _ ⟨c,hc,rfl⟩
  change 0 < c at hc
  have h := Real.rpow_pos_of_pos hc (-P.γ)
  rcases le_total c a with hl|hl
  · exact (mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr hl)).trans
      (Real.rpow_nonneg ha.le _)
  calc
    c ^ (-P.γ) * (c-a) ≤ c ^ (-P.γ) * c :=
      mul_le_mul_of_nonneg_left (sub_le_self _ ha.le) h.le
    _ = c ^ (1 - P.γ) := by
      rw [sub_eq_add_neg,Real.rpow_add hc,Real.rpow_one,mul_comm]
    _ ≤ a ^ (1 - P.γ) := Real.rpow_le_rpow_of_nonpos ha hl (by linarith [P.risk])

lemma gbar_least {a : ℝ} (ha : 0 < a) : IsLUB (surplus a) (gbar a) :=
  isLUB_csSup ⟨_,a,ha,rfl⟩ (surplus_bdd ha)

lemma flow_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    c ^ (-P.γ) * (c-a) ≤ gbar a :=
  (gbar_least ha).1 (show _ ∈ surplus a from ⟨c,hc,rfl⟩)

lemma gbar_nn {a : ℝ} (ha : 0 < a) : 0 ≤ gbar a := by
  simpa using flow_le ha ha

def Γ (i : Bool) (h : I) : ℝ := ∑ t, alpha i h t * gbar (e i h t)
def totalΓ (h : I) : ℝ := ∑ i, Γ i h

lemma Γ_nn (i : Bool) (h : I) : 0 ≤ Γ i h :=
  Finset.sum_nonneg fun t _ => mul_nonneg ((base i).a_pos h t).le (gbar_nn (e_pos i h t))
lemma totalΓ_nn (h : I) : 0 ≤ totalΓ h := Finset.sum_nonneg fun i _ => Γ_nn i h

lemma kkt {i : Bool} {l : Triple} {b : BranchResult} (hs : Clears i l b) :
    ∃ hl ν, FiniteKKT (inner i l hl) b.1 b.2 ν := by
  obtain ⟨hl,hs⟩ := hs
  let M := inner i l hl
  let p : PriceDomain I := ⟨b.1,hs.1⟩
  have hd : b.2 = demand M p :=
    funext fun a => (((finite_demand_from_primitives M).2 p).2.2.1 a _).mp (hs.2.1 a)
  obtain ⟨ν,hk⟩ := demand_has_kkt M p
  rw [← hd] at hk
  exact ⟨hl,ν,hk⟩

lemma W_identity {i : Bool} {l : Triple} {b : BranchResult} (hs : Clears i l b) (h : I) :
    (l h)⁻¹ * W i b h =
      ∑ t, alpha i h t * ((b.2 h t)^(-P.γ) * (b.2 h t - e i h t)) := by
  obtain ⟨hl,ν,hk⟩ := kkt hs
  let M := inner i l hl
  have he := transformed_budget_identity M _ _ ν hk h id
  change (∑ t, effectiveQ M ν h t * (b.1 t * (b.2 h t - e i h t))) =
    (l h)⁻¹ * W i b h at he
  rw [← he]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hf : alpha i h t * (b.2 h t)^(-P.γ) = b.1 t * effectiveQ M ν h t :=
    hk.2.2.2.2.2.1 h t
  rw [← mul_assoc (alpha i h t),hf]
  ring

/-- Lemma 7(i) for every clearing of a branch market, including weights
that do not arise in a full equilibrium. -/
theorem lemma7_branch {i : Bool} {l : Triple} {b : BranchResult} (hs : Clears i l b) (h : I) :
    0 ≤ W i b h ∧ W i b h ≤ l h * Γ i h := by
  obtain ⟨hl,ν,hk⟩ := kkt hs
  constructor
  · rw [W_eq]
    exact (hk.2.2.1 h).2 0
  · apply (inv_mul_le_iff₀ (hl h)).mp
    rw [W_identity hs]
    exact Finset.sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (flow_le (e_pos i h t) (hk.2.1 h t)) ((base i).a_pos h t).le

lemma net_sum {l : Triple} {z : Bool → BranchResult} (hz : ∀ i, Clears i l (z i)) :
    ∑ h, net z h = 0 := by
  unfold net
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  obtain ⟨_,hs⟩ := hz i
  have hc : ∑ h, (z i).2 h t = supply i t := hs.2.2 t
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,supply_stage,hc,sub_self,mul_zero]

def G (z : Bool → BranchResult) (h : I) := ∑ i, W i (z i) h

lemma G_bounds {l : Triple} {z : Bool → BranchResult} (hz : ∀ i, Clears i l (z i)) (h : I) :
    0 ≤ G z h ∧ G z h ≤ l h * totalΓ h := by
  refine ⟨Finset.sum_nonneg fun i _ => (lemma7_branch (hz i) h).1,?_⟩
  rw [totalΓ,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (lemma7_branch (hz i) h).2

lemma net_eq {l : Triple} {z : Bool → BranchResult} (hz : ∀ i, Clears i l (z i)) (h : I) :
    net z h = G z h - (∑ k, G z k)/3 := by
  let D := ∑ i, ∑ t, (z i).1 t * (d i t / 3)
  have he (h : I) : net z h = G z h - D := by
    simp only [net,G,D,W,sub_add_eq_sub_sub,mul_sub,Finset.sum_sub_distrib]
  have hd : (∑ k, G z k)/3 = D := by
    have hh := net_sum hz
    simp only [he,Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hh
    norm_num [I] at hh
    linarith only [hh]
  rw [he,hd]

lemma net_bound {l : Triple} {z : Bool → BranchResult} (hz : ∀ i, Clears i l (z i))
    {B : ℝ} (hB : ∀ k, l k * totalΓ k ≤ B) (h : I) :
    |net z h| ≤ 2 * B / 3 := by
  rw [net_eq hz]
  exact share_bound _ _ (fun k => ⟨(G_bounds hz k).1,(G_bounds hz k).2.trans (hB k)⟩) h

end MarkovEquilibrium.Revision.Branches
