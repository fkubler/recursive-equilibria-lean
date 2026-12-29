import MarkovEquilibrium.BranchExclusions
import MarkovEquilibrium.BranchSigns

/-!
# Selection on the lists of cases from Appendix A.2

The predicates below are the scalar tests after the paper's binding-pattern
reduction. BranchPatterns, BranchElimination, and BranchUniqueness derive the
exhaustive list for the original clearing problem via BranchBridge.
-/

noncomputable section

namespace MarkovEquilibrium.Branch

/-- First branch after reduction: no extra positive multiplier, C at b₁,
A at n with C free, or A at n and C at b₁. -/
def First (y : ℝ) : Prop :=
  0 < y ∧
  ((P₀ y = 0 ∧ 0 ≤ G₁ y (R y) (R y) (XT y)) ∨
   (PC y = 0 ∧ C y ≤ A y) ∨
   (PN y = 0 ∧ Ts y*RAn ≤ Nₐ y*RCt*D y) ∨
   (PN y = 0 ∧ ∃ k : ℝ, 1 ≤ k ∧ fullC y k = 0))

/-- Second branch after reduction: no extra positive multiplier, A at b₂,
or A at b₂ with C at t. -/
def Second (y : ℝ) : Prop :=
  0 < y ∧
  ((P₀ y = 0 ∧ 0 ≤ G₂ y (R y) (R y) (XT y)) ∨
   (PA y = 0 ∧ A y ≤ C y) ∨
   (PAT y = 0 ∧ Z y ≤ RCn*Rs y))

theorem PN_double_cut_excluded (y k : ℝ) (hy : 0 < y) (he : PN y = 0)
    (hk : 1 ≤ k) : 0 < fullC y k := by
  obtain ⟨a,b⟩ := PN_isolated y hy he
  have hd := N_T y a b
  have hn := N_C_wealth y a b
  have hf : 0 < (RCt*D y*Dₐ y)^3*(dn*y^3+dt) := by
    unfold RCt D Dₐ ratioA ratioB RAt RAn RBn RBt dn dt
    positivity
  have hm := mul_le_mul_of_nonneg_right (N_increasing k hk) (pow_nonneg hd.le 3)
  have hp := mul_le_mul_of_nonneg_left (one_le_pow₀ hk (n:=3)) hf.le
  unfold fullC
  linarith only [hm, hp, hn, pow_pos hd 3]

theorem first_free (y : ℝ) (h : First y) :
    P₀ y = 0 ∧ 0 ≤ G₁ y (R y) (R y) (XT y) := by
  rcases h with ⟨hy, h|⟨he, hc⟩|⟨he, hn⟩|⟨he,k,hk,hz⟩⟩
  · exact h
  · exact False.elim (PC_excluded y hy (sub_nonpos.mpr hc) he)
  · exact False.elim (PN_excluded y hy (sub_nonpos.mpr hn) he)
  · exact False.elim ((PN_double_cut_excluded y k hy he hk).ne' hz)

theorem second_free (y : ℝ) (h : Second y) :
    P₀ y = 0 ∧ 0 ≤ G₂ y (R y) (R y) (XT y) := by
  rcases h with ⟨hy, h|⟨he, ha⟩|⟨he, ht⟩⟩
  · exact h
  · exact False.elim (PA_excluded y hy (sub_nonpos.mpr ha) he)
  · exact False.elim (PAT_excluded y hy (sub_nonpos.mpr ht) he)

/-- All three roots have positive denominators, a strict B cut, strict
terminal slackness, and positive wealth at n for A and C. The inequalities
are multiplied by positive common denominators. -/
structure StrictContinuation (y : ℝ) : Prop where
  pos : 0 < y
  cleared : P₀ y = 0
  regular : deriv P₀ y ≠ 0
  price : 0 < R y
  cutB : R y*RBn < Nᵦ y*(RAt+RCt)
  terminalB : eBt*D y < ratioB*Nᵦ y
  terminalA : eAt*XT y < RAt*R y
  terminalC : eCt*XT y < RCt*R y
  wealthA : 0 < WA y (R y) (XT y)
  wealthC : 0 < WC y (R y) (XT y)

theorem strictContinuation (y : ℝ) (h : P₀ y = 0) : StrictContinuation y := by
  obtain ⟨l,m,t,bl,bm,bt,_,_,_,roots⟩ := continuation_cubic
  rcases (roots y).mp h with rfl|rfl|rfl
  · have a := bl.1
    have b := bl.2
    exact ⟨lt_trans (by norm_num) a, h, continuation_simple _ h,
      L_den _ a b, sub_pos.mp (L_cutB _ a b), sub_pos.mp (L_terminalB _ a b),
      sub_pos.mp (L_terminalA _ a b), sub_pos.mp (L_terminalC _ a b),
      L_wealthA _ a b, L_wealthC _ a b⟩
  · have a := bm.1
    have b := bm.2
    exact ⟨lt_trans (by norm_num) a, h, continuation_simple _ h,
      M_den _ a b, sub_pos.mp (M_cutB _ a b), sub_pos.mp (M_terminalB _ a b),
      sub_pos.mp (M_terminalA _ a b), sub_pos.mp (M_terminalC _ a b),
      M_wealthA _ a b, M_wealthC _ a b⟩
  · have a := bt.1
    have b := bt.2
    exact ⟨lt_trans (by norm_num) a, h, continuation_simple _ h,
      H_den _ a b, sub_pos.mp (H_cutB _ a b), sub_pos.mp (H_terminalB _ a b),
      sub_pos.mp (H_terminalA _ a b), sub_pos.mp (H_terminalC _ a b),
      H_wealthA _ a b, H_wealthC _ a b⟩

def consA (y : ℝ) : ℝ := RAn * R y / (y*XT y)

theorem XT_pos (y : ℝ) : 0 < XT y := by
  unfold XT D ratioB RAt RCt RBt RBn
  positivity

/-- The two unique solutions of the reduced systems choose opposite roots.
The current consumption of A differs by a strict rational separator. -/
theorem certified_selection :
    ∃ h l : ℝ, BoxH h ∧ BoxL l ∧
      (∀ y, First y ↔ y = h) ∧ (∀ y, Second y ↔ y = l) ∧
      StrictContinuation h ∧ StrictContinuation l ∧
      0 < G₁ h (R h) (R h) (XT h) ∧ 0 < G₂ l (R l) (R l) (XT l) ∧
      consA h < 1/1000 ∧ 1/1000 < consA l := by
  obtain ⟨l,m,h,bl,bm,bh,_,_,_,roots⟩ := continuation_cubic
  have sl := strictContinuation l ((roots l).mpr (Or.inl rfl))
  have sm := strictContinuation m ((roots m).mpr (Or.inr (Or.inl rfl)))
  have sh := strictContinuation h ((roots h).mpr (Or.inr (Or.inr rfl)))
  have rL := pow_pos sl.price 3
  have rM := pow_pos sm.price 3
  have rH := pow_pos sh.price 3
  have h₁ : 0 < G₁ h (R h) (R h) (XT h) := by
    linarith only [H_selector1 h bh.1 bh.2, rH]
  have h₂ : 0 < G₂ l (R l) (R l) (XT l) := by
    linarith only [L_selector2 l bl.1 bl.2, rL]
  refine ⟨h,l,bh,bl,?_,?_,sh,sl,h₁,h₂,?_,?_⟩
  · intro y
    constructor
    · intro hf
      obtain ⟨he,hw⟩ := first_free y hf
      rcases (roots y).mp he with hy|hy|hy
      · rw [hy] at hw
        linarith only [hw, L_selector1 l bl.1 bl.2, rL]
      · rw [hy] at hw
        linarith only [hw, M_selector1 m bm.1 bm.2, rM]
      · exact hy
    · rintro rfl
      exact ⟨sh.pos, Or.inl ⟨sh.cleared, h₁.le⟩⟩
  · intro y
    constructor
    · intro hs
      obtain ⟨he,hw⟩ := second_free y hs
      rcases (roots y).mp he with hy|hy|hy
      · exact hy
      · rw [hy] at hw
        linarith only [hw, M_selector2 m bm.1 bm.2, rM]
      · rw [hy] at hw
        linarith only [hw, H_selector2 h bh.1 bh.2, rH]
    · rintro rfl
      exact ⟨sl.pos, Or.inl ⟨sl.cleared, h₂.le⟩⟩
  · exact (div_lt_iff₀ (mul_pos sh.pos (XT_pos h))).mpr
      (by linarith only [H_allocation h bh.1 bh.2])
  · exact (lt_div_iff₀ (mul_pos sl.pos (XT_pos l))).mpr
      (by linarith only [L_allocation l bl.1 bl.2])

theorem no_common_selection {x y : ℝ} (hx : First x) (hy : Second y) :
    consA x ≠ consA y := by
  obtain ⟨h,l,_,_,f,g,_,_,_,_,h₁,h₂⟩ := certified_selection
  rw [(f x).mp hx, (g y).mp hy]
  exact (lt_trans h₁ h₂).ne

end MarkovEquilibrium.Branch

