import MarkovEquilibrium.Revision.Common

/-!
Appendix C.2. A policy is written in incoming-ratio form. Thus X(s,k)
and Y(s,k) here are the two values evaluated at L(s,k) in the paper.
"Finitely many pieces" is expressed by monotonicity and a finite set
of destinations of strict changes. Each inverse image of a destination
is an interval. Outside them the map is the identity.
-/
noncomputable section
open scoped Topology
open Set Filter Real Classical
namespace MarkovEquilibrium.Revision.Central
open Sweep TwoAcyclic
variable {S : Type*} [Fintype S]

def J (v w : ℝ → ℝ) (k : ℝ) := v k + exp (-k) * w k
def H (v w : ℝ → ℝ) (k : ℝ) := exp k * v k + w k

theorem H_eq (v w : ℝ → ℝ) (k : ℝ) : H v w k = exp k * J v w k := by
  unfold J H
  rw [mul_add,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

/-- (P1) and (P2). The two shortfall conditions and positivity imply
that each payoff also has a positive value, hence a zero by continuity. -/
structure Good (v w : ℝ → ℝ) : Prop where
  cv : Continuous v
  cw : Continuous w
  bv : ∃ B, ∀ k, v k ≤ B
  bw : ∃ B, ∀ k, w k ≤ B
  lv : ∀ M : ℝ, ∃ k, v k < M
  lw : ∀ M : ℝ, ∃ k, w k < M
  mv : ∀ x y, x < y → v y ≤ 0 → v x < v y
  mw : ∀ x y, x < y → w x ≤ 0 → w y < w x
  pos : ∀ k, 0 < J v w k
  down : StrictAnti (J v w)
  up : StrictMono (H v w)

structure Problem (S : Type*) [Fintype S] where
  q : Kernel S
  v : S → ℝ → ℝ
  w : S → ℝ → ℝ
  good : ∀ s, Good (v s) (w s)

structure Rule (S : Type*) where
  L : S → ℝ → ℝ
  X : S → ℝ → ℝ
  Y : S → ℝ → ℝ

structure Valid (p : Problem S) (D : Set ℝ) (r : Rule S) : Prop where
  maps : ∀ i, MapsTo (r.L i) D D
  mono : ∀ i, MonotoneOn (r.L i) D
  reach : ∃ F : Finset ℝ, ∀ i k, k ∈ D → r.L i k = k ∨ r.L i k ∈ F
  x : ∀ i k, k ∈ D → 0 ≤ r.X i k
  y : ∀ i k, k ∈ D → 0 ≤ r.Y i k
  rise : ∀ i k, k ∈ D → k < r.L i k → r.X i k = 0
  fall : ∀ i k, k ∈ D → r.L i k < k → r.Y i k = 0
  recX : ∀ i k, k ∈ D → r.X i k = p.v i (r.L i k) + p.q.Q i (fun j => r.X j (r.L i k))
  recY : ∀ i k, k ∈ D → r.Y i k = p.w i (r.L i k) + p.q.Q i (fun j => r.Y j (r.L i k))
  idem : ∀ i k, k ∈ D → r.L i (r.L i k) = r.L i k

structure Middle (p : Problem S) (l u : ℝ) (r : Rule S) : Prop where
  le : l ≤ u
  valid : Valid p (Icc l u) r
  left : ∃ i, r.X i l = 0
  right : ∃ i, r.Y i u = 0
  intervals : ∀ i, ∃ a b, l ≤ a ∧ a ≤ b ∧ b ≤ u ∧
    ∀ k ∈ Icc l u, r.L i k = clamp a b k

section Modify
variable {v w : ℝ → ℝ}

theorem add_constant (g : Good v w) {a : ℝ} (ha : 0 ≤ a) :
    Good v (fun k => w k + a) := by
  refine ⟨g.cv,g.cw.add continuous_const,g.bv,?_,g.lv,?_,g.mv,?_,?_,?_,?_⟩
  · obtain ⟨B,hB⟩ := g.bw
    exact ⟨B+a, fun k => add_le_add_right (hB k) _⟩
  · intro M
    obtain ⟨k,hk⟩ := g.lw (M-a)
    exact ⟨k,by linarith⟩
  · intro x y hxy hx
    exact add_lt_add_right (g.mw x y hxy (by linarith)) _
  · intro k
    have hh := g.pos k
    simp only [J] at hh ⊢
    linarith only [hh,mul_nonneg (exp_pos (-k)).le ha]
  · intro x y hxy
    have hh := g.down hxy
    simp only [J] at hh ⊢
    linarith only [hh,mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hxy.le)) ha]
  · intro x y hxy
    have hh := g.up hxy
    simp only [H] at hh ⊢
    linarith only [hh]

/-- Lemma 13, Step 2. Above the cutoff we choose constant minus
exponential payoffs, with an explicit large constant. -/
theorem modify (g : Good v w) (l : ℝ) :
    ∃ v' w' : ℝ → ℝ, Good v' w' ∧ (∀ k ≤ l, v' k = v k ∧ w' k = w k) ∧
      ∀ k ≥ l, v l ≤ v' k := by
  let B := |v l|+1
  let A := B + J v w l/2
  let C := (A-v l)*exp l
  let D := w l+B*exp l
  let f := fun k => A-C*exp (-k)
  let h := fun k => D-B*exp k
  let v' := fun k => if k ≤ l then v k else f k
  let w' := fun k => if k ≤ l then w k else h k
  have h₀ := g.pos l
  have hb : 0 < B := by unfold B; positivity
  have hc : 0 < C := by
    apply mul_pos _ (exp_pos _)
    unfold A B
    linarith [le_abs_self (v l)]
  have hs : exp l * exp (-l) = 1 := by rw [← exp_add, add_neg_cancel,exp_zero]
  have hcd : 0 < D-C := by
    have hz : 0 < exp l * J v w l := mul_pos (exp_pos l) h₀
    have hz' : exp l * J v w l = exp l * v l + w l := (H_eq _ _ _).symm
    unfold D C A
    linarith only [hz,hz']
  have hab : 0 < A-B := by unfold A; linarith
  have hf : f l = v l := by unfold f C; rw [mul_assoc,hs]; ring
  have hh : h l = w l := by unfold h D; ring
  have mf : StrictMono f := by
    intro x y hxy
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (neg_lt_neg hxy)) hc) _
  have mh : StrictAnti h := by
    intro x y hxy
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (exp_lt_exp.mpr hxy) hb) _
  have mj : StrictAnti (J f h) := by
    have e (k : ℝ) : J f h k = A-B+(D-C)*exp (-k) := by
      have hi : exp k * exp (-k) = 1 := by rw [← exp_add, add_neg_cancel,exp_zero]
      unfold J f h
      linear_combination -B * hi
    intro x y hxy
    rw [e,e]
    linarith only [mul_lt_mul_of_pos_left (exp_lt_exp.mpr (neg_lt_neg hxy)) hcd]
  have mk : StrictMono (H f h) := by
    have e (k : ℝ) : H f h k = (A-B)*exp k + (D-C) := by
      have hi : exp k * exp (-k) = 1 := by rw [← exp_add, add_neg_cancel,exp_zero]
      unfold H f h
      linear_combination -C * hi
    intro x y hxy
    rw [e,e]
    linarith only [mul_lt_mul_of_pos_left (exp_lt_exp.mpr hxy) hab]
  have left (k : ℝ) (hk : k ≤ l) : v' k = v k ∧ w' k = w k := ⟨if_pos hk,if_pos hk⟩
  have right (k : ℝ) (hk : l ≤ k) : v' k = f k ∧ w' k = h k := by
    rcases hk.eq_or_lt with rfl|hk
    · exact ⟨(left _ le_rfl).1.trans hf.symm,(left _ le_rfl).2.trans hh.symm⟩
    · exact ⟨if_neg (not_le.mpr hk),if_neg (not_le.mpr hk)⟩
  refine ⟨v',w',?_,left,fun k hk => hf.symm.trans_le ((mf.monotone hk).trans_eq (right _ hk).1.symm)⟩
  have up : StrictMono (H v' w') := by
    intro x y hxy
    unfold H
    rcases le_total y l with hy|hy
    · rw [(left _ hy).1,(left _ hy).2,(left _ (hxy.le.trans hy)).1,(left _ (hxy.le.trans hy)).2]
      exact g.up hxy
    rcases lt_or_ge x l with hx|hx
    · rw [(left _ hx.le).1,(left _ hx.le).2,(right _ hy).1,(right _ hy).2]
      have hl := mk.monotone hy
      simp only [H,hf,hh] at hl
      exact (g.up hx).trans_le hl
    · rw [(right _ hx).1,(right _ hx).2,(right _ hy).1,(right _ hy).2]
      exact mk hxy
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,up⟩
  · exact continuous_if_le continuous_id continuous_const g.cv.continuousOn
      (show Continuous f by unfold f; fun_prop).continuousOn (fun x e => by change x = l at e; rw [e,hf])
  · exact continuous_if_le continuous_id continuous_const g.cw.continuousOn
      (show Continuous h by unfold h; fun_prop).continuousOn (fun x e => by change x = l at e; rw [e,hh])
  · obtain ⟨m,hm⟩ := g.bv
    refine ⟨max m A,fun k => ?_⟩
    rcases le_total k l with hk|hk
    · rw [(left _ hk).1]; exact (hm _).trans (le_max_left _ _)
    · rw [(right _ hk).1]
      exact (sub_le_self _ (mul_pos hc (exp_pos _)).le).trans (le_max_right _ _)
  · obtain ⟨m,hm⟩ := g.bw
    refine ⟨max m D,fun k => ?_⟩
    rcases le_total k l with hk|hk
    · rw [(left _ hk).2]; exact (hm _).trans (le_max_left _ _)
    · rw [(right _ hk).2]
      exact (sub_le_self _ (mul_pos hb (exp_pos _)).le).trans (le_max_right _ _)
  · intro M
    obtain ⟨k,hk⟩ := g.lv (min M (min (v l) 0))
    have hn : k ≤ l := by
      apply le_of_not_gt
      intro hgt
      exact (not_lt.mpr (g.mv l k hgt (hk.trans_le ((min_le_right _ _).trans
        (min_le_right _ _))).le).le) (hk.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    exact ⟨k,(left _ hn).1.trans_lt (hk.trans_le (min_le_left _ _))⟩
  · intro M
    let k := max l ((D-M)/B)
    have he : (D-M)/B < exp k := (le_max_right _ _).trans_lt ((lt_add_one k).trans_le (add_one_le_exp k))
    refine ⟨k,?_⟩
    rw [(right k (le_max_left _ _)).2]
    unfold h
    linarith only [(div_lt_iff₀ hb).mp he]
  · intro x y hxy hy0
    rcases le_total y l with hy|hy
    · rw [(left _ hy).1] at hy0
      rw [(left _ (hxy.le.trans hy)).1,(left _ hy).1]
      exact g.mv _ _ hxy hy0
    rw [(right _ hy).1] at hy0 ⊢
    rcases lt_or_ge x l with hx|hx
    · rw [(left _ hx.le).1]
      have hle := hf.symm.trans_le (mf.monotone hy)
      exact (g.mv x l hx (hle.trans hy0)).trans_le hle
    · rw [(right _ hx).1]; exact mf hxy
  · intro x y hxy hx0
    rcases le_total l x with hx|hx
    · rw [(right _ (hx.trans hxy.le)).2,(right _ hx).2]; exact mh hxy
    rw [(left _ hx).2] at hx0 ⊢
    rcases le_total y l with hy|hy
    · rw [(left _ hy).2]; exact g.mw x y hxy hx0
    · rw [(right _ hy).2]
      rcases hx.eq_or_lt with hx|hx
      · subst x; rw [← hh]; exact mh hxy
      · exact ((mh.antitone hy).trans_eq hh).trans_lt (g.mw _ _ hx hx0)
  · intro k
    rcases le_total k l with hk|hk
    · unfold J
      rw [(left _ hk).1,(left _ hk).2]
      exact g.pos _
    · have hp : 0 < H v' w' l := by
        rw [H_eq]
        apply mul_pos (exp_pos _)
        unfold J
        rw [(left _ le_rfl).1,(left _ le_rfl).2]
        exact h₀
      have hpos := hp.trans_le (up.monotone hk)
      rw [H_eq] at hpos
      exact pos_of_mul_pos_right hpos (exp_pos _).le
  · intro x y hxy
    unfold J
    rcases le_total y l with hy|hy
    · rw [(left _ hy).1,(left _ hy).2,(left _ (hxy.le.trans hy)).1,(left _ (hxy.le.trans hy)).2]
      exact g.down hxy
    rcases lt_or_ge x l with hx|hx
    · rw [(left _ hx.le).1,(left _ hx.le).2,(right _ hy).1,(right _ hy).2]
      have hl := mj.antitone hy
      simp only [J,hf,hh] at hl
      exact hl.trans_lt (g.down hx)
    · rw [(right _ hx).1,(right _ hx).2,(right _ hy).1,(right _ hy).2]
      exact mj hxy

end Modify
end MarkovEquilibrium.Revision.Central
