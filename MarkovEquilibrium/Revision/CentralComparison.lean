import MarkovEquilibrium.Revision.Central
/-! Lemma 13, Step 3. The total-wealth comparison and (108). -/
noncomputable section
open scoped Topology
open Set Real Classical
namespace MarkovEquilibrium.Revision.Central
open Sweep
variable {S : Type*} [Fintype S]

def A (l k : ℝ) := max 1 (exp (-l) * exp k)
def B (l k : ℝ) := max (exp (-k)) (exp (-l))
theorem A_down {k l : ℝ} (h : k ≤ l) : A l k = 1 := by
  rw [A,← exp_add,max_eq_left]
  exact exp_le_one_iff.mpr (by linarith)

theorem weighted {v w : ℝ → ℝ} (g : Good v w) (k l : ℝ) :
    J v w l ≤ A l k * v k + B l k * w k := by
  rcases le_total k l with h|h
  · rw [A_down h,B,max_eq_left (exp_le_exp.mpr (neg_le_neg h)),one_mul]
    exact g.down.antitone h
  · have ha : 1 ≤ exp (-l) * exp k := by
      rw [← exp_add]
      exact one_le_exp_iff.mpr (by linarith)
    rw [A,max_eq_right ha,B,max_eq_right (exp_le_exp.mpr (neg_le_neg h))]
    have hh := mul_le_mul_of_nonneg_left (g.up.monotone h) (exp_pos (-l)).le
    unfold H at hh
    rw [mul_add,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul] at hh
    unfold J
    linarith only [hh]

variable {p : Problem S} {r : Rule S}

def tot (r : Rule S) (l : ℝ) (i : S) (k : ℝ) :=
  A l (r.L i k) * r.X i k + B l (r.L i k) * r.Y i k

theorem weighted_next (h : Valid p univ r) (l : ℝ) (i : S) (k : ℝ) :
    tot r l i k ≤ A l k * r.X i k + B l k * r.Y i k := by
  unfold tot
  rcases lt_trichotomy (r.L i k) k with hd|he|hu
  · rw [h.fall i k (mem_univ _) hd,mul_zero,mul_zero,add_zero,add_zero]
    exact mul_le_mul_of_nonneg_right
      (max_le_max le_rfl (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hd.le) (exp_pos _).le))
      (h.x _ _ (mem_univ _))
  · rw [he]
  · rw [h.rise i k (mem_univ _) hu,mul_zero,mul_zero,zero_add,zero_add]
    exact mul_le_mul_of_nonneg_right (max_le_max (exp_le_exp.mpr (neg_le_neg hu.le)) le_rfl)
      (h.y _ _ (mem_univ _))

theorem linear_Q (q : Kernel S) (i : S) (x y : S → ℝ) (a b : ℝ) :
    q.Q i (fun j => a*x j + b*y j) = a*q.Q i x + b*q.Q i y := by
  simp only [Kernel.Q,Finset.mul_sum,mul_add,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro
  intro
  ring

variable {l : ℝ} {x y : S → ℝ}

/-- Step 3a. Each next-date weighted total is no larger than the value
carried over at the current weights. -/
theorem total_compare (h : Valid p univ r)
    (hx : ∀ i, x i = p.v i l + p.q.Q i x)
    (hy : ∀ i, y i = p.w i l + p.q.Q i y) :
    ∀ i k, x i + exp (-l)*y i ≤ tot r l i k := by
  let Z := fun i => x i + exp (-l)*y i
  have e (i : S) : Z i = J (p.v i) (p.w i) l + p.q.Q i Z := by
    have he := linear_Q p.q i x y 1 (exp (-l))
    simp only [one_mul] at he
    unfold Z J
    rw [he,hx i,hy i]
    ring
  have c : ∀ i, ∀ k ∈ (univ : Set ℝ), 0 ≤ tot r l i k - Z i := by
    obtain ⟨F,hF⟩ := h.reach
    apply p.q.compare_zero r.L (fun i k => tot r l i k - Z i) univ h.maps
      ⟨F,fun i k => hF i k (mem_univ _)⟩
    intro i k hk
    let z := r.L i k
    change p.q.Q i (fun j => tot r l j z - Z j) ≤ tot r l i k - Z i
    rw [p.q.sub,e i]
    have hn := p.q.mono i (fun j => weighted_next h l j z)
    rw [linear_Q] at hn
    unfold tot
    rw [h.recX _ _ hk,h.recY _ _ hk]
    dsimp only [z,tot] at hn ⊢
    linarith only [hn,weighted (p.good i) (r.L i k) l]
  exact fun i k => sub_nonneg.mp (c i k (mem_univ _))

/-- Step 3b. Once a trajectory exits the upper half-line, the other
household has zero wealth. Up to that exit the first payoff only improves. -/
theorem eq108 (h : Valid p univ r)
    (hx : ∀ i, x i = p.v i l + p.q.Q i x)
    (hy : ∀ i, y i = p.w i l + p.q.Q i y)
    (py : ∀ i, 0 ≤ y i) (hv : ∀ i k, l ≤ k → p.v i l ≤ p.v i k) :
    ∀ i k, l ≤ k → x i ≤ r.X i k := by
  intro s k hk
  obtain ⟨F,hF⟩ := h.reach
  let W := (insert k F).filter (fun z => l ≤ z)
  let f := fun p : S × ℝ => r.X p.1 p.2 - x p.1
  have hs : (s,k) ∈ Finset.univ ×ˢ W := Finset.mem_product.mpr
    ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hk⟩⟩
  obtain ⟨⟨i,z⟩,hiz,hm⟩ := Finset.exists_min_image _ f ⟨_,hs⟩
  have hz : z ∈ W := (Finset.mem_product.mp hiz).2
  have hz' : l ≤ z := (Finset.mem_filter.mp hz).2
  by_contra! hnot
  have hneg : r.X i z - x i < 0 := (hm _ hs).trans_lt (sub_neg.mpr hnot)
  rcases lt_or_ge (r.L i z) l with he|he
  · have hf := h.fall i z (mem_univ _) (he.trans_le hz')
    have ht := total_compare h hx hy i z
    rw [tot,A_down he.le,hf] at ht
    linarith only [ht,hneg,mul_nonneg (exp_pos (-l)).le (py i)]
  · have hr : r.L i z ∈ W := by
      rcases hF i z (mem_univ _) with hi|hi
      · rwa [hi]
      · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hi,he⟩
    have hh := p.q.lower i (v := fun j => r.X j (r.L i z) - x j) hneg (fun j =>
      hm (j,r.L i z) (Finset.mem_product.mpr ⟨Finset.mem_univ _,hr⟩))
    rw [p.q.sub] at hh
    linarith only [hh,h.recX i z (mem_univ _),hx i,hv i _ he]

end MarkovEquilibrium.Revision.Central
