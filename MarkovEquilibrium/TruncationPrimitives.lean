import MarkovEquilibrium.FiniteEnergy

/-! Fixed-price truncation by a finite-tree maximum principle. -/

noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace MarkovEquilibrium.TruncationPrimitives
open Model FinitePrimitives Compatibility

variable {N : Type*} [Fintype N]

def children (T : RootedTree N) (n : N) : Finset N :=
  Finset.univ.filter (fun m => m ≠ T.root ∧ T.parent m = n)

def incoming (T : RootedTree N) (mu : ℝ) (q : N → ℝ) (n : N) : ℝ :=
  if n = T.root then mu else q (T.parent n)

/-- `F` is wealth arriving from omitted descendants; it is zero for the finite
auxiliary solution. All other conditions are the primitive local KKT equations. -/
structure LocalKKT (T : RootedTree N) (mu gamma : ℝ) (a e p c q W F : N → ℝ) : Prop where
  c_pos : ∀ n, 0 < c n
  q_pos : ∀ n, 0 < q n
  wealth_nonneg : ∀ n, 0 ≤ W n
  inflow_nonneg : ∀ n, 0 ≤ F n
  marginal : ∀ n, a n * Real.rpow (c n) (-gamma) = p n * q n
  q_le : ∀ n, q n ≤ incoming T mu q n
  complementary : ∀ n, (incoming T mu q n - q n) * W n = 0
  accounting : ∀ n, W n = p n * (c n - e n) + ∑ m ∈ children T n, W m + F n

theorem weighted_children (T : RootedTree N) (f W : N → ℝ) :
    (∑ n, f n * ∑ m ∈ children T n, W m) =
      ∑ n, (if n = T.root then 0 else f (T.parent n)) * W n := by
  classical
  simp only [children, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : m = T.root
  · simp [hm]
  · simp [hm, ← Finset.mul_sum, Finset.sum_ite_eq]

theorem weighted_divergence (T : RootedTree N) (f W : N → ℝ) :
    (∑ n, f n * (W n - ∑ m ∈ children T n, W m)) =
      ∑ n, (f n - if n = T.root then 0 else f (T.parent n)) * W n := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [weighted_children]
  simp only [sub_mul, Finset.sum_sub_distrib]

theorem comparison_identity (T : RootedTree N) (mu gamma : ℝ)
    (a e p c q W F cT qT WT : N → ℝ)
    (h : LocalKKT T mu gamma a e p c q W F)
    (hT : LocalKKT T mu gamma a e p cT qT WT (fun _ => 0)) (f : N → ℝ) :
    (∑ n, f n * (p n * (cT n - c n))) =
      (∑ n, (f n - if n = T.root then 0 else f (T.parent n)) * (WT n - W n)) +
        ∑ n, f n * F n := by
  have he : ∀ n, p n * (cT n - c n) =
      (WT n - W n) - (∑ m ∈ children T n, (WT m - W m)) + F n := by
    intro n
    rw [hT.accounting n, h.accounting n, Finset.sum_sub_distrib]
    ring
  simp_rw [he, mul_add]
  rw [Finset.sum_add_distrib, weighted_divergence]

theorem crossing_boundary_nonneg {r rT q qT W WT : ℝ}
    (hqr : q ≤ r) (hqTrT : qT ≤ rT) (hW : 0 ≤ W) (hWT : 0 ≤ WT)
    (hcomp : (r - q) * W = 0) (hcompT : (rT - qT) * WT = 0) :
    0 ≤ ((if q < qT then 1 else 0) - (if r < rT then 1 else 0)) * (WT - W) := by
  split_ifs with hq hr hr
  · norm_num
  · have hdrop : 0 < r - q := by linarith
    have hz : W = 0 := (mul_eq_zero.mp hcomp).resolve_left hdrop.ne'
    simpa [hz] using hWT
  · have hdrop : 0 < rT - qT := by linarith
    have hz : WT = 0 := (mul_eq_zero.mp hcompT).resolve_left hdrop.ne'
    simpa [hz] using hW
  · norm_num

theorem consumption_lt_of_q_gt {gamma a p c d q r : ℝ}
    (hgamma : 0 < gamma) (ha : 0 < a) (hp : 0 < p) (hc : 0 < c) (hd : 0 < d)
    (hmc : a * Real.rpow c (-gamma) = p * q)
    (hmd : a * Real.rpow d (-gamma) = p * r) (hqr : r < q) : c < d := by
  have hm : a * d ^ (-gamma) < a * c ^ (-gamma) := by
    change a * Real.rpow d (-gamma) < a * Real.rpow c (-gamma)
    rw [hmc, hmd]
    exact mul_lt_mul_of_pos_left hqr hp
  exact (Real.rpow_lt_rpow_iff_of_neg hd hc (neg_neg_of_pos hgamma)).mp
    ((mul_lt_mul_left ha).mp hm)

/-- Removing nonnegative omitted-subtree wealth lowers every effective marginal
value. This is the core fixed-price truncation comparison. -/
theorem truncation_q_le (T : RootedTree N) (mu gamma : ℝ)
    (a e p c q W F cT qT WT : N → ℝ)
    (hgamma : 0 < gamma) (ha : ∀ n, 0 < a n) (hp : ∀ n, 0 < p n)
    (h : LocalKKT T mu gamma a e p c q W F)
    (hT : LocalKKT T mu gamma a e p cT qT WT (fun _ => 0)) : ∀ n, qT n ≤ q n := by
  let f : N → ℝ := fun n => if q n < qT n then 1 else 0
  have hboundary : ∀ n,
      0 ≤ (f n - if n = T.root then 0 else f (T.parent n)) * (WT n - W n) := by
    intro n
    have hi := crossing_boundary_nonneg (h.q_le n) (hT.q_le n)
      (h.wealth_nonneg n) (hT.wealth_nonneg n) (h.complementary n) (hT.complementary n)
    by_cases hn : n = T.root
    · simpa only [incoming, hn, ↓reduceIte, lt_self_iff_false, f] using hi
    · simpa only [incoming, hn, ↓reduceIte, f] using hi
  have hnonneg : 0 ≤ ∑ n, f n * (p n * (cT n - c n)) := by
    rw [comparison_identity T mu gamma a e p c q W F cT qT WT h hT f]
    apply add_nonneg (Finset.sum_nonneg fun n _ => hboundary n)
    apply Finset.sum_nonneg
    intro n _
    exact mul_nonneg (by dsimp [f]; split_ifs <;> norm_num) (h.inflow_nonneg n)
  have hnonpos : ∀ n, f n * (p n * (cT n - c n)) ≤ 0 := by
    intro n
    dsimp [f]
    split_ifs with hq
    · have hlt := consumption_lt_of_q_gt hgamma (ha n) (hp n) (hT.c_pos n) (h.c_pos n)
        (hT.marginal n) (h.marginal n) hq
      exact (by simpa using (mul_neg_of_pos_of_neg (hp n) (sub_neg.mpr hlt)).le)
    · simp
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun n _ => hnonpos n)).mp
    (le_antisymm (Finset.sum_nonpos fun n _ => hnonpos n) hnonneg)
  intro n
  by_contra hn
  have hq : q n < qT n := lt_of_not_ge hn
  have hlt := consumption_lt_of_q_gt hgamma (ha n) (hp n) (hT.c_pos n) (h.c_pos n)
    (hT.marginal n) (h.marginal n) hq
  have hzn := hz n (Finset.mem_univ n)
  simp only [f, hq, ↓reduceIte, one_mul] at hzn
  exact (ne_of_lt (mul_neg_of_pos_of_neg (hp n) (sub_neg.mpr hlt))) hzn

theorem truncation_consumption_ge (T : RootedTree N) (mu gamma : ℝ)
    (a e p c q W F cT qT WT : N → ℝ)
    (hgamma : 0 < gamma) (ha : ∀ n, 0 < a n) (hp : ∀ n, 0 < p n)
    (h : LocalKKT T mu gamma a e p c q W F)
    (hT : LocalKKT T mu gamma a e p cT qT WT (fun _ => 0)) : ∀ n, c n ≤ cT n := by
  have hq := truncation_q_le T mu gamma a e p c q W F cT qT WT hgamma ha hp h hT
  intro n
  by_contra hn
  have hc : cT n < c n := lt_of_not_ge hn
  have hm := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_neg (hT.c_pos n) hc (neg_neg_of_pos hgamma)) (ha n)
  change a n * Real.rpow (c n) (-gamma) < a n * Real.rpow (cT n) (-gamma) at hm
  rw [h.marginal n, hT.marginal n] at hm
  exact (not_lt_of_ge (hq n)) ((mul_lt_mul_left (hp n)).mp hm)

theorem LocalKKT.q_le_mu {T : RootedTree N} {mu gamma : ℝ} {a e p c q W F : N → ℝ}
    (h : LocalKKT T mu gamma a e p c q W F) : ∀ n, q n ≤ mu := by
  have hi : ∀ k n, T.depth n = k → q n ≤ mu := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro n hn
      by_cases hroot : n = T.root
      · simpa only [incoming, hroot, ↓reduceIte] using h.q_le n
      · have hd := T.depth_parent n hroot
        have hpar := ih (T.depth (T.parent n)) (by omega) (T.parent n) rfl
        have hqn := h.q_le n
        simp only [incoming, hroot, ↓reduceIte] at hqn
        exact hqn.trans hpar
  exact fun n => hi _ n rfl

theorem LocalKKT.q_le_ancestor {T : RootedTree N} {mu gamma : ℝ} {a e p c q W F : N → ℝ}
    (h : LocalKKT T mu gamma a e p c q W F) {r n : N} (hr : T.Ancestor r n) : q n ≤ q r := by
  have hstep : ∀ n, q n ≤ q (T.parent n) := by
    intro n
    by_cases hn : n = T.root
    · simp [hn, T.parent_root]
    · simpa only [incoming, hn, ↓reduceIte] using h.q_le n
  have hi : ∀ k n, q n ≤ q ((T.parent^[k]) n) := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      rw [Function.iterate_succ_apply']
      exact (ih n).trans (hstep _)
  obtain ⟨k, _, he⟩ := hr
  simpa only [he] using hi k n

theorem consumption_eq_of_q_eq {gamma a p c d q r : ℝ}
    (hgamma : 0 < gamma) (ha : 0 < a) (hp : 0 < p) (hc : 0 < c) (hd : 0 < d)
    (hmc : a * Real.rpow c (-gamma) = p * q)
    (hmd : a * Real.rpow d (-gamma) = p * r) (hqr : q = r) : c = d := by
  have he : a * c ^ (-gamma) = a * d ^ (-gamma) := by
    change a * Real.rpow c (-gamma) = a * Real.rpow d (-gamma)
    rw [hmc, hmd, hqr]
  exact (Real.rpow_left_inj hc.le hd.le (neg_ne_zero.mpr hgamma.ne')).mp
    (mul_left_cancel₀ ha.ne' he)

/-- The finite root surplus is no larger than the infinite root surplus. -/
theorem truncation_root_wealth_le (T : RootedTree N) (mu gamma : ℝ)
    (a e p c q W F cT qT WT : N → ℝ)
    (hgamma : 0 < gamma) (ha : ∀ n, 0 < a n) (hp : ∀ n, 0 < p n)
    (h : LocalKKT T mu gamma a e p c q W F)
    (hT : LocalKKT T mu gamma a e p cT qT WT (fun _ => 0)) : WT T.root ≤ W T.root := by
  have hq := truncation_q_le T mu gamma a e p c q W F cT qT WT hgamma ha hp h hT
  by_cases hroot : qT T.root = mu
  · let f : N → ℝ := fun n => if qT n = mu then 1 else 0
    have hzero : ∀ n, f n * (p n * (cT n - c n)) = 0 := by
      intro n
      dsimp [f]
      split_ifs with hn
      · have heq : qT n = q n := le_antisymm (hq n) (by rw [hn]; exact h.q_le_mu n)
        have heqc := consumption_eq_of_q_eq hgamma (ha n) (hp n) (hT.c_pos n) (h.c_pos n)
          (hT.marginal n) (h.marginal n) heq
        simp [heqc]
      · simp
    have hbound : ∀ n, (if n = T.root then WT T.root - W T.root else 0) ≤
        (f n - if n = T.root then 0 else f (T.parent n)) * (WT n - W n) := by
      intro n
      by_cases hn : n = T.root
      · subst n
        simp [f, hroot]
      · simp only [hn, ↓reduceIte]
        dsimp [f]
        split_ifs with hnode hparent hparent
        · norm_num
        · have hpq : qT (T.parent n) ≤ mu := hT.q_le_mu _
          have hnp : qT n ≤ qT (T.parent n) := by
            simpa only [incoming, hn, ↓reduceIte] using hT.q_le n
          exact False.elim (hparent (le_antisymm hpq (hnode ▸ hnp)))
        · have hdrop : 0 < incoming T mu qT n - qT n := by
            simp only [incoming, hn, ↓reduceIte, hparent]
            exact sub_pos.mpr (lt_of_le_of_ne (hT.q_le_mu n) hnode)
          have hz : WT n = 0 := (mul_eq_zero.mp (hT.complementary n)).resolve_left hdrop.ne'
          simpa [hz] using h.wealth_nonneg n
        · norm_num
    have hsumlow : WT T.root - W T.root ≤
        ∑ n, (f n - if n = T.root then 0 else f (T.parent n)) * (WT n - W n) := by
      simpa using Finset.sum_le_sum (fun n (_ : n ∈ Finset.univ) => hbound n)
    have hid := comparison_identity T mu gamma a e p c q W F cT qT WT h hT f
    simp only [hzero, Finset.sum_const_zero] at hid
    have hF : 0 ≤ ∑ n, f n * F n := by
      apply Finset.sum_nonneg
      intro n _
      exact mul_nonneg (by dsimp [f]; split_ifs <;> norm_num) (h.inflow_nonneg n)
    linarith
  · have hdrop : 0 < incoming T mu qT T.root - qT T.root := by
      simp only [incoming, ↓reduceIte]
      exact sub_pos.mpr (lt_of_le_of_ne (hT.q_le_mu T.root) hroot)
    have hz : WT T.root = 0 :=
      (mul_eq_zero.mp (hT.complementary T.root)).resolve_left hdrop.ne'
    simpa [hz] using h.wealth_nonneg T.root

theorem exists_binding_plateau_root (T : RootedTree N) (mu : ℝ) (q : N → ℝ)
    (hle : ∀ n, q n ≤ incoming T mu q n) (n : N) :
    q n = mu ∨ ∃ r, T.Ancestor r n ∧ q r = q n ∧ q r < incoming T mu q r := by
  have hi : ∀ k n, T.depth n = k →
      q n = mu ∨ ∃ r, T.Ancestor r n ∧ q r = q n ∧ q r < incoming T mu q r := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro n hn
      rcases lt_or_eq_of_le (hle n) with hdrop | heq
      · exact Or.inr ⟨n, ancestor_self T n, rfl, hdrop⟩
      · by_cases hroot : n = T.root
        · left
          simpa only [incoming, hroot, ↓reduceIte] using heq
        · have hd := T.depth_parent n hroot
          simp only [incoming, hroot, ↓reduceIte] at heq
          rcases ih (T.depth (T.parent n)) (by omega) (T.parent n) rfl with hfree | ⟨r, hr, hrq, hrd⟩
          · exact Or.inl (heq.trans hfree)
          · exact Or.inr ⟨r, (ancestor_edge T hroot).mpr (Or.inr hr), hrq.trans heq.symm, hrd⟩
  exact hi _ n rfl

theorem crra_ratio_eq {gamma a p c d q r : ℝ}
    (hgamma : 0 < gamma) (ha : 0 < a) (hp : 0 < p) (hc : 0 < c) (hd : 0 < d)
    (hq : 0 < q) (hr : 0 < r)
    (hmc : a * Real.rpow c (-gamma) = p * q)
    (hmd : a * Real.rpow d (-gamma) = p * r) :
    c / d = Real.rpow r (1 / gamma) / Real.rpow q (1 / gamma) := by
  rw [crra_stationarity_solve ha hgamma hp hq hc hmc,
    crra_stationarity_solve ha hgamma hp hr hd hmd]
  change (a ^ (1 / gamma) * p ^ (-(1 / gamma)) * q ^ (-(1 / gamma))) /
      (a ^ (1 / gamma) * p ^ (-(1 / gamma)) * r ^ (-(1 / gamma))) =
      r ^ (1 / gamma) / q ^ (1 / gamma)
  rw [Real.rpow_neg hq.le, Real.rpow_neg hr.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos ha (1 / gamma)),
    ne_of_gt (Real.rpow_pos_of_pos hp (-(1 / gamma))),
    ne_of_gt (Real.rpow_pos_of_pos hq (1 / gamma)),
    ne_of_gt (Real.rpow_pos_of_pos hr (1 / gamma))]
  ring

theorem finite_consumption_le_floor_at_binding (T : RootedTree N) (mu gamma : ℝ)
    (a e p c q W : N → ℝ)
    (hp : ∀ n, 0 < p n) (h : LocalKKT T mu gamma a e p c q W (fun _ => 0))
    (n : N) (hbind : q n < incoming T mu q n) : c n ≤ e n := by
  have hz : W n = 0 := (mul_eq_zero.mp (h.complementary n)).resolve_left (sub_pos.mpr hbind).ne'
  have hacc := h.accounting n
  rw [hz] at hacc
  have hsum : 0 ≤ ∑ m ∈ children T n, W m :=
    Finset.sum_nonneg fun m _ => h.wealth_nonneg m
  have hflow : p n * (c n - e n) ≤ 0 := by linarith
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hflow (hp n))

/-- A primitive bound on the original plan gives a horizon-independent bound
on its fixed-price finite auxiliary demand. -/
theorem truncation_consumption_bound (T : RootedTree N) (mu gamma : ℝ)
    (a e p c q W F cT qT WT : N → ℝ)
    (hgamma : 0 < gamma) (ha : ∀ n, 0 < a n) (hp : ∀ n, 0 < p n)
    (h : LocalKKT T mu gamma a e p c q W F)
    (hT : LocalKKT T mu gamma a e p cT qT WT (fun _ => 0))
    (m E : ℝ) (hm : 0 < m) (hclow : ∀ n, m ≤ c n)
    (hcupper : ∀ n, c n ≤ E) (heupper : ∀ n, e n ≤ E) :
    ∀ n, cT n ≤ E ^ 2 / m := by
  have hq := truncation_q_le T mu gamma a e p c q W F cT qT WT hgamma ha hp h hT
  intro n
  have hE : 0 < E := (h.c_pos n).trans_le (hcupper n)
  have hratio : cT n / c n ≤ E / m := by
    rcases exists_binding_plateau_root T mu qT hT.q_le n with hfree | ⟨r, hrn, hrq, hrbind⟩
    · have hqe : qT n = q n := le_antisymm (hq n) (by rw [hfree]; exact h.q_le_mu n)
      have hce := consumption_eq_of_q_eq hgamma (ha n) (hp n) (hT.c_pos n) (h.c_pos n)
        (hT.marginal n) (h.marginal n) hqe
      rw [hce, div_self (h.c_pos n).ne']
      exact (one_le_div hm).mpr ((hclow n).trans (hcupper n))
    · have hrootcap : cT r ≤ E :=
        (finite_consumption_le_floor_at_binding T mu gamma a e p cT qT WT hp hT r hrbind).trans
          (heupper r)
      have hratn := crra_ratio_eq hgamma (ha n) (hp n) (hT.c_pos n) (h.c_pos n)
        (hT.q_pos n) (h.q_pos n) (hT.marginal n) (h.marginal n)
      have hratr := crra_ratio_eq hgamma (ha r) (hp r) (hT.c_pos r) (h.c_pos r)
        (hT.q_pos r) (h.q_pos r) (hT.marginal r) (h.marginal r)
      have hratle : cT n / c n ≤ cT r / c r := by
        rw [hratn, hratr, hrq]
        apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos (hT.q_pos n) _).le
        exact Real.rpow_le_rpow (h.q_pos n).le (h.q_le_ancestor hrn) (one_div_pos.mpr hgamma).le
      apply hratle.trans
      apply (div_le_div_iff₀ (h.c_pos r) hm).mpr
      exact mul_le_mul hrootcap (hclow r) hm.le hE.le
  have h1 : cT n ≤ (E / m) * c n := (div_le_iff₀ (h.c_pos n)).mp hratio
  have h2 : (E / m) * c n ≤ (E / m) * E :=
    mul_le_mul_of_nonneg_left (hcupper n) (div_pos hE hm).le
  calc
    cT n ≤ (E / m) * E := h1.trans h2
    _ = E ^ 2 / m := by ring

end MarkovEquilibrium.TruncationPrimitives
