import Mathlib

/-! Section 7.2, the myopic illustration on p. 16. Household names
are zero-based. Each step takes a possible new shock, so five steps
correspond to histories of length six including the initial shock.
The support count is symbolic and valid for any number of steps. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Illustration
open Classical Set
abbrev I := Fin 3
abbrev Allocation := I → ℝ

def initial : Allocation := fun j => if j = 0 then 1 else 0.95
def factor (c : Allocation) (j : I) := (1.9:ℝ)/(2.9-c j)
def step (c : Allocation) (j : I) : Allocation :=
  fun h => if h = j then 1 else factor c j * c h

structure Valid (c : Allocation) : Prop where
  clears : ∑ i, c i = 2.9
  cap : ∀ i, c i ≤ 1
  rich : ∃! i, c i = 1

lemma start : Valid initial := by
  refine ⟨?_,?_,⟨0,rfl,?_⟩⟩
  · norm_num [Fin.sum_univ_three,initial,show (2:I) ≠ 0 by decide]
  · intro i
    unfold initial
    split <;> norm_num
  · intro i
    by_cases h : i = 0
    · exact fun _ => h
    norm_num [initial,h]

variable {c v : Allocation} {j : I}
lemma Valid.free (h : Valid c) (j : I) : 0.9 ≤ c j := by
  have u := h.clears
  rw [Fin.sum_univ_three] at u
  fin_cases j
  · change 0.9 ≤ c 0
    linarith [h.cap 1,h.cap 2]
  · change 0.9 ≤ c 1
    linarith [h.cap 0,h.cap 2]
  · change 0.9 ≤ c 2
    linarith [h.cap 0,h.cap 1]

lemma Valid.scale (h : Valid c) (j : I) : 0 < factor c j :=
  div_pos (by norm_num) (by linarith [h.cap j])
lemma Valid.shrink (h : Valid c) (e : c j ≠ 1) : factor c j < 1 := by
  rw [factor,div_lt_iff₀ (by linarith [h.cap j] : 0 < 2.9 - c j)]
  linarith [(h.cap j).lt_of_ne e]

lemma same (e : c j = 1) : step c j = c := by
  funext i
  by_cases hi : i = j
  · subst i; simp [step,e]
  norm_num [step,hi,factor,e]

lemma Valid.next (h : Valid c) (j : I) : Valid (step c j) := by
  by_cases e : c j = 1
  · rwa [same e]
  have lower (i : I) (hi : i ≠ j) : step c j i < 1 := by
    rw [step,if_neg hi]
    exact (mul_le_of_le_one_right (h.scale j).le (h.cap i)).trans_lt (h.shrink e)
  refine ⟨?_,fun i => ?_,⟨j,if_pos rfl,fun i hi => by_contra fun e => (lower i e).ne hi⟩⟩
  · have he (i : I) : step c j i = factor c j * c i +
        (if i = j then 1-factor c j*c j else 0) := by
      by_cases h : i = j
      · subst i; simp [step]
      simp [step,h]
    simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,h.clears,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have hs : factor c j * (2.9-c j) = 1.9 :=
      div_mul_cancel₀ _ (by linarith [h.cap j])
    linarith only [hs]
  · by_cases hi : i = j
    · subst i; simp [step]
    exact (lower i hi).le

/-- The household most recently rich is uniquely recoverable.
The adjustment factor equals its consumption after the next switch. -/
lemma recover (hc : Valid c) (hv : Valid v) (e : step c j = step v j)
    (cj : c j ≠ 1) (vj : v j ≠ 1) : c = v := by
  have le (x y : Allocation) (a : Valid x) (b : Valid y) (hx : x j ≠ 1)
      (eq : step x j = step y j) : factor x j ≤ factor y j := by
    obtain ⟨i,hi,_⟩ := a.rich
    have ne : i ≠ j := fun e => hx (e ▸ hi)
    have g := congrFun eq i
    simp only [step,if_neg ne,hi,mul_one] at g
    exact g.trans_le (mul_le_of_le_one_right (b.scale j).le (b.cap i))
  have ef := le_antisymm (le c v hc hv cj e) (le v c hv hc vj e.symm)
  funext i
  by_cases hi : i = j
  · subst i
    have he : factor c j * (2.9-c j) = 1.9 := div_mul_cancel₀ _ (by linarith [hc.cap j])
    have he' : factor v j * (2.9-v j) = 1.9 := div_mul_cancel₀ _ (by linarith [hv.cap j])
    rw [← ef] at he'
    exact sub_right_injective (mul_left_cancel₀ (hc.scale j).ne' (he.trans he'.symm))
  have eq := congrFun e i
  simp only [step,if_neg hi,ef] at eq
  exact mul_left_cancel₀ (hv.scale j).ne' eq

lemma different (hc : Valid c) (e : c j ≠ 1) : step c j ≠ initial := by
  intro h
  have hj : initial j = 1 := h ▸ (show step c j j = 1 from if_pos rfl)
  have zero : j = 0 := start.rich.unique hj rfl
  obtain ⟨i,hi,_⟩ := hc.rich
  have ne : i ≠ j := fun he => e (he ▸ hi)
  have extra : ∃ k : I, k ≠ j ∧ k ≠ i := by
    exact (show ∀ a b : I, ∃ k : I, k ≠ a ∧ k ≠ b by decide) j i
  obtain ⟨k,hk,hki⟩ := extra
  have eq₁ := congrFun h i
  have eq₂ := congrFun h k
  have ne' : i ≠ 0 := zero ▸ ne
  have hk' : k ≠ 0 := zero ▸ hk
  simp only [step,initial,if_neg ne,if_neg ne'] at eq₁
  simp only [step,initial,if_neg hk,if_neg hk'] at eq₂
  have eq := mul_left_cancel₀ (hc.scale j).ne' (eq₂.trans eq₁.symm)
  exact hki (hc.rich.unique (eq.trans hi) hi)


abbrev Edge := Σ _ : Allocation, I
def moves (X : Finset Allocation) : Finset Edge :=
  X.sigma (fun c => Finset.univ.filter fun j => c j ≠ 1)
def dest (e : Edge) := step e.1 e.2
def support : ℕ → Finset Allocation
  | 0 => {initial}
  | n+1 => insert initial ((moves (support n)).image dest)

lemma mem_moves {e : Edge} {X : Finset Allocation} :
    e ∈ moves X ↔ e.1 ∈ X ∧ e.1 e.2 ≠ 1 := by simp [moves]

lemma succ {n : ℕ} :
    c ∈ support (n+1) ↔ c = initial ∨
      ∃ v ∈ support n, ∃ j, v j ≠ 1 ∧ step v j = c := by
  rw [support,Finset.mem_insert,Finset.mem_image]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨⟨v,j⟩,he,h⟩
    exact ⟨v,(mem_moves.mp he).1,j,(mem_moves.mp he).2,h⟩
  · rintro ⟨v,hv,j,e,h⟩
    exact ⟨⟨v,j⟩,mem_moves.mpr ⟨hv,e⟩,h⟩

lemma valid {n : ℕ} (hc : c ∈ support n) : Valid c := by
  induction n generalizing c with
  | zero => rw [support,Finset.mem_singleton] at hc; exact hc.symm ▸ start
  | succ n ih =>
    rcases succ.mp hc with rfl|⟨v,hv,j,_,rfl⟩
    · exact start
    exact (ih hv).next _

lemma nested (n : ℕ) : support n ⊆ support (n+1) := by
  induction n with
  | zero =>
    intro c hc
    exact succ.mpr (Or.inl (Finset.mem_singleton.mp hc))
  | succ n ih =>
    intro c hc
    rcases succ.mp hc with h|⟨v,hv,j,e,h⟩
    · exact succ.mpr (.inl h)
    exact succ.mpr (.inr ⟨v,ih hv,j,e,h⟩)

/-- Histories allow arbitrary repeated shocks, including a repetition
of the current leader. Every finite history has positive probability
under independent equiprobable shocks. -/
def run (l : List I) := l.foldl step initial

lemma possible {n : ℕ} : c ∈ support n ↔ ∃ l : List I, l.length = n ∧ run l = c := by
  induction n generalizing c with
  | zero => simp [support,run]; exact eq_comm
  | succ n ih =>
    constructor
    · intro hc
      have h : ∃ v ∈ support n, ∃ j, step v j = c := by
        by_cases e : c ∈ support n
        · obtain ⟨j,hj,_⟩ := (valid e).rich
          exact ⟨c,e,j,same hj⟩
        rcases succ.mp hc with rfl|⟨v,hv,j,_,h⟩
        · exact (e (by cases n <;> simp [support])).elim
        exact ⟨v,hv,j,h⟩
      obtain ⟨v,hv,j,hj⟩ := h
      obtain ⟨l,hl,rfl⟩ := ih.mp hv
      exact ⟨l ++ [j],by simp [hl],by simpa [run,List.foldl_append] using hj⟩
    · rintro ⟨l,hl,rfl⟩
      induction l using List.reverseRecOn with
      | nil => simp at hl
      | append_singleton l j _ =>
        have hv : run l ∈ support n := ih.mpr ⟨l,by simpa using hl,rfl⟩
        have h : run (l ++ [j]) = step (run l) j := by simp [run,List.foldl_append]
        rw [h]
        by_cases e : run l j = 1
        · rw [same e]; exact nested n hv
        exact succ.mpr (.inr ⟨run l,hv,j,e,rfl⟩)

lemma move_inj (n : ℕ) : InjOn dest (moves (support n) : Set Edge) := by
  rintro ⟨c,j⟩ hc ⟨v,k⟩ hv h
  obtain ⟨a,b⟩ := mem_moves.mp hc
  obtain ⟨d,e⟩ := mem_moves.mp hv
  change step c j = step v k at h
  have hj : step c j j = 1 := if_pos rfl
  have hk : step c j k = 1 := by rw [h]; exact if_pos rfl
  have eq := ((valid a).next j).rich.unique hj hk
  subst k
  have e' := recover (valid a) (valid d) h b e
  cases e'
  rfl

lemma card_moves (n : ℕ) : (moves (support n)).card = (support n).card*2 := by
  rw [moves,Finset.card_sigma]
  have h (c : Allocation) (hc : c ∈ support n) :
      (Finset.univ.filter (fun j => c j ≠ 1)).card = 2 := by
    obtain ⟨j,hj,u⟩ := (valid hc).rich
    have e : (Finset.univ.filter (fun i => c i ≠ 1)) =
        (Finset.univ : Finset I).erase j := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and,and_true]
      exact not_congr ⟨u i,fun h => h.symm ▸ hj⟩
    rw [e,Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [I]
  rw [Finset.sum_congr rfl h,Finset.sum_const,smul_eq_mul]

lemma card_succ (n : ℕ) : (support (n+1)).card = (support n).card*2+1 := by
  have h : initial ∉ (moves (support n)).image dest := by
    intro hn
    obtain ⟨⟨c,j⟩,hc,e⟩ := Finset.mem_image.mp hn
    exact different (valid (mem_moves.mp hc).1) (mem_moves.mp hc).2 e
  rw [support,Finset.card_insert_of_not_mem h,Finset.card_image_of_injOn (move_inj n),card_moves]

theorem count (n : ℕ) : (support n).card + 1 = 2^(n+1) := by
  induction n with
  | zero => simp [support]
  | succ n ih =>
    rw [card_succ,pow_succ _ (n+1),← ih]
    omega

theorem five : (support 5).card = 63 := by
  have h := count 5
  norm_num at h
  omega

/-- A decimal pair printed to the nearest ten-thousandth,
with a strictly smaller than half-unit error in each component. -/
def Rounded (c : Allocation) (x y : ℝ) : Prop :=
  c 0 = 1 ∧ |c 1-x| < 1/20000 ∧ |c 2-y| < 1/20000

set_option maxHeartbeats 2400000 in
theorem examples :
    Rounded (run [1,0]) 0.9867 0.9133 ∧
    Rounded (run [1,2,0]) 0.9318 0.9682 ∧
    Rounded (run [1,2,0,1,0]) 0.9821 0.9179 := by
  norm_num [abs_lt,Rounded,run,step,factor,initial,show (2:I) ≠ 0 by decide,
    show (1:I) ≠ 2 by decide,show (2:I) ≠ 1 by decide,show (0:I) ≠ 2 by decide]

theorem floors (l : List I) (h : I) :
    0.9 ≤ run l h ∧ run l h ≤ 1 ∧ 0.5 < run l h := by
  have v : Valid (run l) := valid (possible.mpr ⟨l,rfl,rfl⟩)
  exact ⟨v.free h,v.cap h,(show (0.5:ℝ) < 0.9 by norm_num).trans_le (v.free h)⟩


/-- All length-n shock lists have positive probability under the
specified uniform independent law. -/
theorem positive_probability (n : ℕ) (c : Allocation) :
    c ∈ support n ↔ ∃ l : List I, l.length = n ∧ run l = c ∧ 0 < (1/3:ℝ)^l.length := by
  rw [possible]
  exact ⟨fun ⟨l,h,e⟩ => ⟨l,h,e,by positivity⟩,fun ⟨l,h,e,_⟩ => ⟨l,h,e⟩⟩

end MarkovEquilibrium.Revision.Illustration
