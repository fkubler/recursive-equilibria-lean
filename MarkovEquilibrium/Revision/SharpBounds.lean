import MarkovEquilibrium.Revision.SharpSolution
/-! The uniform branch bounds of Appendix B.4, Step 5. -/
noncomputable section
open Set Real Classical Filter
open scoped Topology
namespace MarkovEquilibrium.Revision.ThreeRoots.Setup
open Model Branch
set_option maxHeartbeats 2200000
variable {γ ι : ℝ} (q : Setup γ ι)

def Jmax := q.J true + q.J false
def resourcesMax := 1 + q.d + q.Ω + 2
def supplyMin := min q.d q.tail
def budgetMax := ∑ t, ∑ h, (q.R 1 1 true h t + q.R 1 1 false h t)
def U := 1 + q.budgetMax / q.supplyMin
def Small (η : ℝ) : Prop :=
  η ≤ 1 ∧ η * (2*q.U^(γ-1)) < (q.K/(1+q.d))^γ

lemma min_pos : 0 < q.supplyMin := lt_min q.dp q.tail_pos
lemma min_le (t : I) : q.supplyMin ≤ q.supply t := by
  fin_cases t
  · exact min_le_left _ _
  · exact min_le_left _ _
  · exact min_le_right _ _
lemma max_pos : 0 < q.budgetMax := Finset.sum_pos (fun _ _ =>
  Finset.sum_pos (fun _ _ => add_pos (q.R_pos one_pos one_pos _ _ _)
    (q.R_pos one_pos one_pos _ _ _)) Finset.univ_nonempty) Finset.univ_nonempty
lemma U_pos : 0 < q.U := add_pos one_pos (div_pos q.max_pos q.min_pos)
lemma small_exists : ∃ η, 0 < η ∧ q.Small η := by
  let b := (q.K/(1+q.d))^γ
  let a := 2*q.U^(γ-1)
  have hb : 0 < b := rpow_pos_of_pos (div_pos q.kp (add_pos one_pos q.dp)) _
  have ha : 0 < a := mul_pos (by norm_num) (rpow_pos_of_pos q.U_pos _)
  obtain ⟨η,hη,hh⟩ := exists_between (lt_min one_pos (div_pos hb ha))
  exact ⟨η,hη,(hh.trans_le (min_le_left _ _)).le,
    (lt_div_iff₀ ha).mp (hh.trans_le (min_le_right _ _))⟩

variable {q} {η ε : ℝ} {i : Bool} {x : Triple} {z : Plan}
namespace Solution
variable (s : q.Solution η ε i x z)
include s

set_option linter.unusedSectionVars false in
lemma w₀ (h : I) : q.wealth η ε i x z h 0 =
    x 0 ^ γ * (q.cons η ε i x z h 0 - q.e ε i h 0) + q.wealth η ε i x z h 1 := by
  simp only [wealth,I,Fin.sum_univ_succ]
  norm_num [show (1:I) ≤ 2 by decide]
set_option linter.unusedSectionVars false in
lemma w₁ (h : I) : q.wealth η ε i x z h 1 =
    x 1 ^ γ * (q.cons η ε i x z h 1 - q.e ε i h 1) + q.wealth η ε i x z h 2 := by
  simp only [wealth,I,Fin.sum_univ_succ]
  norm_num [show (1:I) ≤ 2 by decide,show ¬ (2:I) ≤ 1 by decide,show (2:I) ≠ 0 by decide]
set_option linter.unusedSectionVars false in
lemma w₂ (h : I) : q.wealth η ε i x z h 2 =
    x 2 ^ γ * (q.cons η ε i x z h 2 - q.e ε i h 2) := by
  simp only [wealth,I,Fin.sum_univ_succ]
  norm_num [show ¬ (2:I) ≤ 1 by decide,show (2:I) ≠ 0 by decide]

lemma zero {h t : I} (lt : prev z h t < z h t) : q.wealth η ε i x z h t = 0 :=
  (mul_eq_zero.mp (s.bind h t)).resolve_left (sub_pos.mpr lt).ne'

lemma stays {h t : I} (ht : 0 < q.wealth η ε i x z h t) : z h t = prev z h t :=
  sub_eq_zero.mp ((mul_eq_zero.mp (s.bind h t)).resolve_right ht.ne')

lemma nonneg (hη : 0 ≤ η) (hε : 0 ≤ ε) (h t : I) :
    0 ≤ q.cons η ε i x z h t :=
  div_nonneg (mul_nonneg (q.R_nn hη hε _ _ _) (zero_le_one.trans (s.zp h t))) (s.xp t).le

lemma price_lower (hη : 0 ≤ η) (hε : 0 ≤ ε) (h t : I) :
    q.R η ε i h t * z h t ≤ q.resources ε i t * x t := by
  apply (div_le_iff₀ (s.xp t)).mp
  exact (Finset.single_le_sum (f := fun j => q.cons η ε i x z j t)
    (fun j _ => s.nonneg hη hε _ _) (Finset.mem_univ h)).trans_eq (s.clear t)

lemma expenses (hη : 0 ≤ η) (hε : 0 ≤ ε) (h : I) :
    q.wealth η ε i x z h 0 ≤ ∑ t, q.R η ε i h t * x t ^ (γ-1) := by
  let pay := fun t => q.R η ε i h t * x t ^ (γ-1)
  have nn t : 0 ≤ pay t :=
    mul_nonneg (q.R_nn hη hε _ _ _) (rpow_pos_of_pos (s.xp t) _).le
  have cap (t : I) (he : z h t = 1) :
      x t ^ γ * (q.cons η ε i x z h t - q.e ε i h t) ≤ pay t := by
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ (q.e_nn hε _ _ _))
      (rpow_pos_of_pos (s.xp t) γ).le).trans_eq ?_
    rw [cons,he,mul_one]
    unfold pay
    rw [rpow_sub_one (s.xp t).ne']
    ring
  have control₂ (h1 : z h 1 = 1) : q.wealth η ε i x z h 2 ≤ pay 2 := by
    rcases (s.mono h 2).eq_or_lt with e|e
    · rw [s.w₂]; exact cap 2 (e.symm.trans h1)
    rw [s.zero e]; exact nn _
  have control₁ (h0 : z h 0 = 1) : q.wealth η ε i x z h 1 ≤ pay 1 + pay 2 := by
    rcases (s.mono h 1).eq_or_lt with e|e
    · have h1 := e.symm.trans h0
      rw [s.w₁]; exact add_le_add (cap 1 h1) (control₂ h1)
    rw [s.zero e]; exact add_nonneg (nn _) (nn _)
  change _ ≤ ∑ t, pay t
  rw [Fin.sum_univ_three,add_assoc]
  rcases (s.mono h 0).eq_or_lt with e|e
  · have h0 : z h 0 = 1 := e.symm
    rw [s.w₀]
    exact add_le_add (cap 0 h0) (control₁ h0)
  rw [s.zero e]
  exact add_nonneg (nn _) (add_nonneg (nn _) (nn _))

lemma sum_wealth :
    ∑ h, q.wealth η ε i x z h 0 = ∑ t, x t ^ γ * q.supply t := by
  have h0 (j : I) : (0:I) ≤ j := Fin.zero_le _
  simp only [wealth,if_pos (h0 _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,s.clear,← q.sum_resources ε i t]
  ring

lemma price_upper (hη : η ∈ Icc (0:ℝ) 1) (hε : ε ∈ Icc (0:ℝ) 1) (t : I) :
    x t ≤ q.U := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hh (h t : I) : q.R η ε i h t ≤ q.R 1 1 true h t + q.R 1 1 false h t := by
    have a : q.R η ε i h t ≤ q.R 1 1 i h t := by
      cases i <;> fin_cases h <;> fin_cases t <;> simp [R,hε.2,hη.2]
    refine a.trans ?_
    cases i
    · exact le_add_of_nonneg_left (q.R_nn zero_le_one zero_le_one _ _ _)
    · exact le_add_of_nonneg_right (q.R_nn zero_le_one zero_le_one _ _ _)
  have ih : x j ^ γ * q.supplyMin ≤ q.budgetMax * x j ^ (γ-1) := by
    apply le_trans (mul_le_mul_of_nonneg_left (q.min_le j) (rpow_pos_of_pos (s.xp j) _).le)
    apply le_trans (Finset.single_le_sum (f := fun t => x t ^ γ * q.supply t)
      (fun u _ => mul_nonneg (rpow_pos_of_pos (s.xp u) _).le
        (q.supply_pos u).le) (Finset.mem_univ j))
    rw [← s.sum_wealth]
    apply le_trans (Finset.sum_le_sum fun h _ => s.expenses hη.1 hε.1 h)
    rw [Finset.sum_comm,budgetMax,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro u _
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro h _
    exact mul_le_mul (hh h u)
      (rpow_le_rpow (s.xp u).le (hj u (Finset.mem_univ _)) (by linarith [q.risk]))
      (rpow_pos_of_pos (s.xp u) _).le ((q.R_nn hη.1 hε.1 i h u).trans (hh h u))
  have hm : x j * q.supplyMin ≤ q.budgetMax := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos (s.xp j) (γ-1))
    rw [mul_right_comm,mul_power γ (s.xp j)]
    exact ih
  exact (hj t (Finset.mem_univ _)).trans (((le_div_iff₀ q.min_pos).mpr hm).trans
    (le_add_of_nonneg_left zero_le_one))

end Solution
end MarkovEquilibrium.Revision.ThreeRoots.Setup
