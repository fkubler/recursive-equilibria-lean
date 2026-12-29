import MarkovEquilibrium.Revision.JumpValue

/-! Comparison at jumps of an adjustment rule, Appendix C.2, Step 2. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Jump
open Model Filter Real Classical
open TwoPath (m c m_pos m_ratio econ)
open scoped Topology
variable {S : Type*} [Fintype S]
variable (M : Economy Bool S) (H : S → Piece)

def share (x z : ℝ) := min 1 (exp (x-z))
lemma share_pos (x z : ℝ) : 0 < share x z := lt_min zero_lt_one (exp_pos _)
lemma share_cont (z : ℝ) : Continuous (fun x => share x z) := by unfold share; fun_prop
lemma share_one {x z : ℝ} (h : z ≤ x) : share x z = 1 :=
  min_eq_left (one_le_exp_iff.mpr (sub_nonneg.mpr h))

lemma share_factor (x z y : ℝ) : share x z * factor z y ≤ factor x y := by
  rw [factor, mul_max_of_nonneg _ _ (share_pos _ _).le]
  apply max_le
  · rw [mul_one]
    exact (min_le_left _ _).trans (le_max_left _ _)
  calc
    _ ≤ exp (x-z) * exp (z-y) := mul_le_mul_of_nonneg_right (min_le_right _ _) (exp_pos _).le
    _ = exp (x-y) := by rw [← exp_add]; congr 1; ring
    _ ≤ _ := le_max_right _ _

lemma factor_share (x z y : ℝ) : share x z ≤ factor x y * share y z := by
  unfold share
  rw [mul_min_of_nonneg _ _ (fp _ _).le]
  apply le_min
  · rw [mul_one]
    exact (min_le_left _ _).trans (le_max_left _ _)
  calc
    _ ≤ exp (x-z) := min_le_right _ _
    _ = exp (x-y) * exp (y-z) := by rw [← exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le

lemma cost_order (s : S) (x z : ℝ) (hz : (H s).L z = z) :
    share x z * cost M H s z ≤ cost M H s x := by
  rw [cost,hz,fe le_rfl,one_mul,cost]
  let y := (H s).L x
  rcases le_total z y with h|h
  · have he : m M true s z ≤ m M true s y := by
      apply mul_le_mul_of_nonneg_left _ (M.taste_pos true s).le
      exact Real.rpow_le_rpow_of_nonpos ((econ M).pos₂ s y)
        (sub_le_sub_left (((econ M).strict_c s).monotone h) _) (neg_nonpos.mpr (M.gamma_pos _).le)
    exact mul_le_mul ((min_le_left _ _).trans (le_max_left _ _)) he
      (m_pos M _ _ _).le (fp _ _).le
  have he : m M false s z ≤ m M false s y := by
    apply mul_le_mul_of_nonneg_left _ (M.taste_pos false s).le
    exact Real.rpow_le_rpow_of_nonpos ((econ M).pos₁ s y)
      (((econ M).strict_c s).monotone h) (neg_nonpos.mpr (M.gamma_pos _).le)
  calc
    _ ≤ exp (x-z) * m M true s z := mul_le_mul_of_nonneg_right (min_le_right _ _) (m_pos _ _ _ _).le
    _ = exp x * m M false s z := by rw [m_ratio,← mul_assoc,← exp_add,sub_eq_add_neg]
    _ ≤ exp x * m M false s y := mul_le_mul_of_nonneg_left he (exp_pos _).le
    _ = exp (x-y) * m M true s y := by rw [m_ratio,← mul_assoc,← exp_add,sub_eq_add_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (m_pos _ _ _ _).le

theorem iter_order (h : Bool) (z : ℝ) (n : ℕ) (s : S) (x : ℝ)
    (link : (H s).L x = (H s).L z ∨
      ((H s).L z = z ∧ Linked (fun t => (H t).L) z ((H s).L x))) :
    share x z * iter M H h n s z ≤ iter M H h n s x := by
  induction n generalizing s x with
  | zero => simp [iter]
  | succ n ih =>
    simp only [iter,update,mul_add]
    rcases link with e | ⟨hz,C,hC,hlink⟩
    · have b := share_factor x z ((H s).L z)
      rw [cost,cost,e]
      apply add_le_add
      · rw [← mul_assoc,← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right b (m_pos M _ _ _).le) (M.pledgeable_nonneg _ _)
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right b
          (Q_nonneg M _ _ fun _ => iter_nn _ _ _ _ _ _)
    have b := cost_order M H s x z hz
    apply add_le_add
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right b (M.pledgeable_nonneg _ _)
    rw [hz,fe le_rfl,one_mul]
    let y := (H s).L x
    have step (t : S) : share y z * iter M H h n t z ≤ iter M H h n t y := by
      apply ih
      rcases hlink y hC t with ht | ⟨ht,hmem⟩
      · exact Or.inl ht
      · exact Or.inr ⟨ht,C,hmem,hlink⟩
    have hq := Q_mono M s step
    rw [Q_mul] at hq
    exact (mul_le_mul_of_nonneg_right (factor_share x z y)
      (Q_nonneg M s _ fun _ => iter_nn M H h n _ z)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq (fp _ _).le)

theorem F_order (sol : Consistent M H) (h : Bool) (s : S) (x z : ℝ)
    (hz : (H s).L z = z)
    (link : Linked (fun t => (H t).L) z ((H s).L x)) :
    share x z * F M H h s z ≤ F M H h s x :=
  le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (limit M H sol h s z)) (limit M H sol h s x)
    (Eventually.of_forall fun n => iter_order M H h z n s x (.inr ⟨hz,link⟩))

end MarkovEquilibrium.Revision.Jump
