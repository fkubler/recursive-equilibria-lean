import MarkovEquilibrium.Revision.CentralSwap
/-! The box and a priori wealth and ratio estimates, Appendix C.2. -/
noncomputable section
open Set Real Classical
namespace MarkovEquilibrium.Revision.Central
open Sweep
variable {S : Type*} [Fintype S] {p : Problem S} {r : Rule S}

theorem Good.zero {v w : ℝ → ℝ} (g : Good v w) : ∃ k, v k = 0 := by
  obtain ⟨k,hk⟩ := g.lv 0
  obtain ⟨t,ht⟩ := g.lw 0
  have hv : 0 < v t := by
    have hj := g.pos t
    unfold J at hj
    linarith [mul_neg_of_pos_of_neg (exp_pos (-t)) ht]
  have hkt : k ≤ t := le_of_not_gt (fun h =>
    (hv.trans (g.mv t k h hk.le)).asymm hk)
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc hkt g.cv.continuousOn (show (0 : ℝ) ∈
    Icc (v k) (v t) from ⟨hk.le,hv.le⟩)
  exact ⟨z,hz⟩

structure Box (p : Problem S) where
  lo : ℝ
  hi : ℝ
  a : S → ℝ
  b : S → ℝ
  M : ℝ
  pos : 0 < M
  vx : ∀ i k, p.v i k ≤ (1-p.q.β)*M
  wy : ∀ i k, p.w i k ≤ (1-p.q.β)*M
  shortX : ∀ i, p.v i lo + p.q.β*M < 0
  shortY : ∀ i, p.w i hi + p.q.β*M < 0
  left : ∀ i, p.v i (a i) = 0
  right : ∀ i, p.w i (b i) = 0

theorem box (p : Problem S) [Nonempty S] : Nonempty (Box p) := by
  choose A hA using fun i => (p.good i).bv
  choose B hB using fun i => (p.good i).bw
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ
    (fun i => max (A i) (B i)) Finset.univ_nonempty
  let C := max 1 (max (A s) (B s))
  have cp : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have bd i : max (A i) (B i) ≤ C := (hs i (Finset.mem_univ _)).trans (le_max_right _ _)
  let M := C/(1-p.q.β)
  have hp := sub_pos.mpr p.q.lt
  have mp := div_pos cp hp
  have eq : (1-p.q.β)*M = C := mul_div_cancel₀ C hp.ne'
  have neg : 0 < p.q.β*M := mul_pos p.q.pos mp
  choose l hl using fun i => (p.good i).lv (-(p.q.β*M))
  choose u hu using fun i => (p.good i).lw (-(p.q.β*M))
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ l Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  choose a ha using fun i => (p.good i).zero
  choose b hb using fun i => (p.good i).swap.zero
  refine ⟨l i,u j,a,fun i => -b i,M,mp,?_,?_,?_,?_,ha,hb⟩
  · intro t k
    rw [eq]; exact (hA t k).trans ((le_max_left _ _).trans (bd t))
  · intro t k
    rw [eq]; exact (hB t k).trans ((le_max_right _ _).trans (bd t))
  · intro t
    have ht := hl t
    rcases (hi t (Finset.mem_univ _)).eq_or_lt with e|h
    · rw [e]; linarith
    linarith [(p.good t).mv _ _ h (by linarith)]
  · intro t
    have ht := hu t
    rcases (hj t (Finset.mem_univ _)).eq_or_lt with e|h
    · rw [← e]; linarith
    linarith [(p.good t).mw _ _ h (by linarith)]

theorem Box.order (b : Box p) (i : S) :
    b.lo < b.a i ∧ b.a i < b.b i ∧ b.b i < b.hi := by
  have hp := mul_pos p.q.pos b.pos
  have h₁ := b.left i
  have h₂ := b.right i
  have hx := b.shortX i
  have hy := b.shortY i
  have hj := (p.good i).pos (b.b i)
  simp only [J,h₂,mul_zero,add_zero] at hj
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    rcases h.eq_or_lt with e|e
    · rw [e] at h₁; linarith
    linarith [(p.good i).mv _ _ e (by linarith)]
  · by_contra! h
    rcases h.eq_or_lt with e|e
    · rw [e] at hj; linarith
    linarith [(p.good i).mv _ _ e h₁.le]
  · by_contra! h
    rcases h.eq_or_lt with e|e
    · rw [e] at hy; linarith
    linarith [(p.good i).mw _ _ e (by linarith)]


theorem Valid.wealth (h : Valid p univ r) (b : Box p)
    {V g : S → ℝ → ℝ} (hg : ∀ i k, g i k ≤ (1-p.q.β)*b.M)
    (recV : ∀ i k, k ∈ (univ : Set ℝ) → V i k =
      g i (r.L i k) + p.q.Q i (fun j => V j (r.L i k))) :
    ∀ i k, V i k ≤ b.M := by
  obtain ⟨F,hF⟩ := h.reach
  have iq (i : S) (k : ℝ) (hk : k ∈ (univ : Set ℝ)) :
      p.q.Q i (fun j => b.M - V j (r.L i k)) ≤ b.M - V i k := by
    rw [p.q.sub i (fun _ => b.M) (fun j => V j (r.L i k))]
    linarith only [recV i k hk,hg i (r.L i k),
      p.q.upper i (v := fun _ => b.M) b.pos.le (fun _ => le_rfl)]
  exact fun i k => sub_nonneg.mp (p.q.compare_zero r.L (fun i k => b.M - V i k)
    univ h.maps ⟨F,fun i k => hF i k (mem_univ _)⟩ iq i k (mem_univ _))

theorem Valid.bounded [Nonempty S] (h : Valid p univ r) :
    ∃ l a, ∀ i k, r.L i k ∈ Icc l a := by
  obtain ⟨b⟩ := box p
  have hp := mul_pos p.q.pos b.pos
  have x := h.wealth b b.vx h.recX
  have y := h.wealth b b.wy h.recY
  refine ⟨b.lo,b.hi,fun i k => ⟨?_,?_⟩⟩
  · by_contra! hn
    have hs := b.shortX i
    linarith only [hs,h.x i k (mem_univ _),h.recX i k (mem_univ _),
      p.q.upper i (v := fun j => r.X j (r.L i k)) b.pos.le (fun j => x j _),
      (p.good i).mv _ _ hn (show p.v i b.lo ≤ 0 by linarith)]
  · by_contra! hn
    have hs := b.shortY i
    linarith only [hs,h.y i k (mem_univ _),h.recY i k (mem_univ _),
      p.q.upper i (v := fun j => r.Y j (r.L i k)) b.pos.le (fun j => y j _),
      (p.good i).mw _ _ hn (show p.w i b.hi ≤ 0 by linarith)]

end MarkovEquilibrium.Revision.Central
