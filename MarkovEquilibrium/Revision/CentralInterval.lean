import MarkovEquilibrium.Revision.CentralBounds
/-! Appendix C.2, Lemma 12. The constant interval and the separated-endpoint
construction, including the argument for the third shock. -/
noncomputable section
open Set Real Classical
namespace MarkovEquilibrium.Revision.Central
open Sweep TwoAcyclic
variable {S : Type*} [Fintype S] {p : Problem S} {l u : ℝ}

def ExistsMiddle (p : Problem S) : Prop := ∃ l u r, Middle p l u r

def ConstantInterval (p : Problem S) : Prop :=
  ∃ (l u : ℝ) (X Y : S → ℝ → ℝ), l ≤ u ∧
    (∀ i k, k ∈ Icc l u → X i k = p.v i k + p.q.Q i (fun j => X j k)) ∧
    (∀ i k, k ∈ Icc l u → Y i k = p.w i k + p.q.Q i (fun j => Y j k)) ∧
    (∀ i k, k ∈ Icc l u → 0 ≤ X i k) ∧ (∀ i k, k ∈ Icc l u → 0 ≤ Y i k) ∧
    (∃ i, X i l = 0) ∧ (∃ i, Y i u = 0)

theorem lemma12_I (c : ConstantInterval p) : ExistsMiddle p := by
  obtain ⟨l,u,X,Y,h,rx,ry,hx,hy,lx,uy⟩ := c
  refine ⟨l,u,⟨fun _ k => k,X,Y⟩,h,?_,lx,uy,fun _ =>
    ⟨l,u,le_rfl,h,le_rfl,fun k hk => (clamp_fixed hk).symm⟩⟩
  exact ⟨fun _ _ h => h,fun _ _ _ _ _ h => h,⟨∅,fun _ _ _ => Or.inl rfl⟩,
    hx,hy,fun _ k _ h => (lt_irrefl k h).elim,fun _ k _ h => (lt_irrefl k h).elim,
    rx,ry,fun _ _ _ => rfl⟩

def Clip (q : Kernel S) (A B : S → ℝ) (v V : S → ℝ → ℝ) : Prop :=
  ∀ i k, k ∈ Icc (A i) (B i) → V i k = v i k +
    q.Q i (fun j => max 0 (V j (clamp (A j) (B j) k)))

structure Separate (p : Problem S) (l u : ℝ) (A B : S → ℝ) (X Y : S → ℝ → ℝ) : Prop where
  gap : l < u
  ab : ∀ i, l ≤ A i ∧ A i ≤ B i ∧ B i ≤ u
  top : ∃ i, A i = u
  bottom : ∃ i, B i = l
  rx : Clip p.q A B p.v X
  ry : Clip p.q A B p.w Y
  px : ∀ i, 0 ≤ X i (A i)
  py : ∀ i, 0 ≤ Y i (B i)
  zx : ∀ i, l < A i → X i (A i) = 0
  zy : ∀ i, B i < u → Y i (B i) = 0

variable {A B : S → ℝ} {X Y : S → ℝ → ℝ}

theorem third (hs : Fintype.card S ≤ 3) (h : Separate p l u A B X Y)
    {i j : S} (hi : A i < B i) (hji : j ≠ i) : A j = B j := by
  obtain ⟨s,hsu⟩ := h.top
  obtain ⟨t,htl⟩ := h.bottom
  have se := le_antisymm (h.ab s).2.1 ((h.ab s).2.2.trans_eq hsu.symm)
  have te := le_antisymm (h.ab t).2.1 (htl.trans_le (h.ab t).1)
  have st : s ≠ t := fun e => h.gap.ne (htl.symm.trans ((congrArg B e.symm).trans
    (se.symm.trans hsu)))
  have si : s ≠ i := fun e => hi.ne (e ▸ se)
  have ti : t ≠ i := fun e => hi.ne (e ▸ te)
  by_contra hne
  have sj : s ≠ j := fun e => hne (e ▸ se)
  have tj : t ≠ j := fun e => hne (e ▸ te)
  have n : ({s,t,j,i} : Finset S).card = 4 := by
    simp [st,si,sj,ti,tj,hji]
  have hm := Finset.card_le_univ ({s,t,j,i} : Finset S)
  omega

theorem Clip.nonneg {q : Kernel S} {v V : S → ℝ → ℝ} (h : Clip q A B v V)
    (i : S) {x k : ℝ} (hx : x ∈ Icc (A i) (B i)) (hk : k ∈ Icc (A i) (B i))
    (hp : 0 ≤ V i x) (hm : v i k ≤ 0 → v i x < v i k)
    (fixed : ∀ j, j ≠ i → A j = B j) : 0 ≤ V i k := by
  let W := fun a j => max 0 (V j (clamp (A j) (B j) a))
  have q0 : 0 ≤ q.Q i (W k) :=
    mul_nonneg q.pos.le (Finset.sum_nonneg fun j _ =>
      mul_nonneg (q.nn _ _) (le_max_left _ _))
  have qa : q.Q i (W x) - q.Q i (W k) ≤ q.β * V i x := by
    rw [← q.sub]
    apply q.upper i hp
    intro j
    by_cases e : j = i
    · subst j
      unfold W
      rw [clamp_fixed hx,max_eq_right hp]
      exact sub_le_self _ (le_max_left _ _)
    · unfold W
      rw [fixed j e,clamp,clamp,max_eq_left (min_le_left _ _),
        max_eq_left (min_le_left _ _),sub_self]
      exact hp
  have ex : V i x = v i x + q.Q i (W x) := h i _ hx
  have ek : V i k = v i k + q.Q i (W k) := h i _ hk
  by_contra! hn
  linarith only [ex,ek,qa,hn,hm (by linarith),mul_le_mul_of_nonneg_right q.lt.le hp]


theorem lemma12_II (hs : Fintype.card S ≤ 3) (h : Separate p l u A B X Y) :
    ExistsMiddle p := by
  have ab i := (h.ab i).2.1
  have px (i : S) (k : ℝ) (hk : k ∈ Icc (A i) (B i)) : 0 ≤ X i k := by
    rcases hk.1.eq_or_lt with e|e
    · rw [← e]; exact h.px i
    exact h.rx.nonneg i ⟨le_rfl,ab i⟩ hk (h.px i) ((p.good i).mv _ _ e)
      (fun _ => third hs h (e.trans_le hk.2))
  have py (i : S) (k : ℝ) (hk : k ∈ Icc (A i) (B i)) : 0 ≤ Y i k := by
    rcases hk.2.eq_or_lt with e|e
    · rw [e]; exact h.py i
    exact h.ry.nonneg i ⟨ab i,le_rfl⟩ hk (h.py i) ((p.good i).mw _ _ e)
      (fun _ => third hs h (hk.1.trans_lt e))
  let r : Rule S := ⟨L A B, fun i k => X i (L A B i k),fun i k => Y i (L A B i k)⟩
  have mem (i : S) (k : ℝ) : L A B i k ∈ Icc (A i) (B i) := clamp_mem (ab i) k
  have rx (i : S) (k : ℝ) : k < L A B i k → X i (L A B i k) = X i (A i) :=
    fun hk => congrArg _ (clamp_up hk)
  have ry (i : S) (k : ℝ) : L A B i k < k → Y i (L A B i k) = Y i (B i) :=
    fun hk => congrArg _ (clamp_down (ab i) hk)
  refine ⟨l,u,r,h.gap.le,?_,?_,?_,fun i =>
    ⟨A i,B i,(h.ab i).1,ab i,(h.ab i).2.2,fun _ _ => rfl⟩⟩
  · obtain ⟨F,hF⟩ := reach A B ab
    refine ⟨fun i k _ => ⟨(h.ab i).1.trans (mem i k).1,(mem i k).2.trans (h.ab i).2.2⟩,
      fun i _ _ _ _ hxy => max_le_max le_rfl (min_le_min le_rfl hxy),
      ⟨F,fun i k _ => hF i k⟩,fun i k _ => px i _ (mem i k),fun i k _ => py i _ (mem i k),
      ?_,?_,?_,?_,fun i k _ => clamp_fixed (mem i k)⟩
    · intro i k hk hr
      have e : L A B i k = A i := clamp_up hr
      exact (rx i k hr).trans (h.zx i ((hk.1.trans_lt hr).trans_eq e))
    · intro i k hk hf
      have e : L A B i k = B i := clamp_down (ab i) hf
      exact (ry i k hf).trans (h.zy i (e.symm.trans_lt (hf.trans_le hk.2)))
    · intro i k _
      have eq j := max_eq_right (px j _ (mem j (L A B i k)))
      exact (h.rx i _ (mem i k)).trans (congrArg (fun V => p.v i (L A B i k) + p.q.Q i V)
        (funext eq))
    · intro i k _
      have eq j := max_eq_right (py j _ (mem j (L A B i k)))
      exact (h.ry i _ (mem i k)).trans (congrArg (fun V => p.w i (L A B i k) + p.q.Q i V)
        (funext eq))
  · obtain ⟨i,hi⟩ := h.top
    have e := h.gap.trans_eq hi.symm
    exact ⟨i,(rx i l (e.trans_le (mem i l).1)).trans (h.zx i e)⟩
  · obtain ⟨i,hi⟩ := h.bottom
    have e := hi.trans_lt h.gap
    exact ⟨i,(ry i u ((mem i u).2.trans_lt e)).trans (h.zy i e)⟩

end MarkovEquilibrium.Revision.Central
