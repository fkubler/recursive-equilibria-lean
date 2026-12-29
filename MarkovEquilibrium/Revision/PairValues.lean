import MarkovEquilibrium.Revision.CentralInterval

/-! A direct two-shock proof of the central interval lemma. We work with
a positive linear map of state-by-state flows. A vector of different
ratios in the two states is permitted. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Pair
open Classical Set Central Sweep
open scoped Topology
variable {S : Type*} [Fintype S]

namespace Values
variable (q : Kernel S)

def A : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun := fun x s => x s - q.Q s x
  map_add' := by
    intro x y
    ext i
    simp only [Pi.add_apply,Kernel.Q,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro c x
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    have e : q.Q i (c • x) = c * q.Q i x := by
      simp only [Kernel.Q,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    ring

theorem inject : Function.Injective (A q) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v h
  have e : q.Active Finset.univ (fun _ _ => 0) 0 v := by
    intro s
    have hs : v s - q.Q s v = 0 := congrFun h s
    simpa only [Finset.mem_univ,if_true,zero_add] using sub_eq_zero.mp hs
  exact q.unique e (fun s => by simp [Kernel.Q])

def V : (S → ℝ) ≃ₗ[ℝ] (S → ℝ) :=
  (LinearEquiv.ofBijective (A q) ⟨inject q,LinearMap.injective_iff_surjective.mp (inject q)⟩).symm

lemma cont : Continuous (V q) := (V q).toLinearMap.continuous_of_finiteDimensional

lemma recV (x : S → ℝ) (s : S) : V q x s = x s + q.Q s (V q x) := by
  let f := LinearEquiv.ofBijective (A q) ⟨inject q,LinearMap.injective_iff_surjective.mp (inject q)⟩
  exact sub_eq_iff_eq_add.mp (show V q x s - q.Q s (V q x) = x s from
    congrFun (f.apply_symm_apply x) s)

lemma positive {x : S → ℝ} (h : ∀ s, 0 ≤ x s) (i : S) : 0 ≤ V q x i :=
  q.nonnegative (fun s => (le_add_of_nonneg_left (h s)).trans_eq (recV q x s).symm) i

lemma beyond {x : S → ℝ} {i : S} (h : ∀ s, s ≠ i → 0 ≤ x s)
    (hi : 0 ≤ V q x i) (s : S) : 0 ≤ V q x s := by
  letI : Nonempty S := ⟨s⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (V q x) Finset.univ_nonempty
  by_contra! neg
  have nj := (hj s (Finset.mem_univ _)).trans_lt neg
  have ne : j ≠ i := by rintro rfl; exact (not_lt.mpr hi) nj
  have lt := q.lower j (v := V q x) nj (fun t => hj t (Finset.mem_univ _))
  exact (not_lt.mpr ((le_add_of_nonneg_left (h _ ne)).trans_eq (recV q x j).symm)) lt

lemma mono {x y : S → ℝ} (h : ∀ s, x s ≤ y s) (i : S) : V q x i ≤ V q y i := by
  have e := positive q (x := y-x) (fun s => sub_nonneg.mpr (h s)) i
  rwa [map_sub,Pi.sub_apply,sub_nonneg] at e

lemma strict {x y : S → ℝ} (h : ∀ s, x s ≤ y s) {i : S} (hi : x i < y i) :
    V q x i < V q y i :=
  (recV q x i).trans_lt ((add_lt_add_of_lt_of_le hi (q.mono i (mono q h))).trans_eq
    (recV q y i).symm)

lemma negative {x : S → ℝ} (h : ∀ s, x s < 0) (i : S) : V q x i < 0 := by
  have e := strict q (y := 0) (fun s => (h s).le) (h i)
  simpa using e

lemma cap {x : S → ℝ} {M : ℝ} (hm : 0 ≤ M) (h : ∀ s, x s ≤ (1-q.β)*M) (i : S) :
    V q x i ≤ M := by
  apply sub_nonneg.mp
  apply q.nonnegative (v := fun s => M - V q x s) _ i
  intro j
  change _ ≤ M - V q x j
  rw [q.sub j (fun _ => M) (V q x)]
  linarith only [recV q x j,h j,q.upper j (v := fun _ => M) hm (fun _ => le_rfl)]

end Values

open Values
variable {p : Problem S} (b : Box p)

lemma v_sign (s : S) {k : ℝ} (h : b.a s ≤ k) : 0 ≤ p.v s k := by
  rcases h.eq_or_lt with e|lt
  · rw [← e,b.left]
  by_contra! neg
  linarith [(p.good s).mv _ _ lt neg.le,b.left s]

lemma w_sign (s : S) {k : ℝ} (h : k ≤ b.b s) : 0 ≤ p.w s k := by
  rcases h.eq_or_lt with e|lt
  · rw [e,b.right]
  by_contra! neg
  linarith [(p.good s).mw _ _ lt neg.le,b.right s]

lemma v_short (s : S) : p.v s b.lo < 0 := by linarith [b.shortX s,mul_pos p.q.pos b.pos]
lemma w_short (s : S) : p.w s b.hi < 0 := by linarith [b.shortY s,mul_pos p.q.pos b.pos]

def X (p : Problem S) (s : S) (k : ℝ) := V p.q (fun i => p.v i k) s
def Y (p : Problem S) (s : S) (k : ℝ) := V p.q (fun i => p.w i k) s

lemma cx (p : Problem S) (s : S) : Continuous (X p s) :=
  (continuous_apply s).comp ((cont p.q).comp (continuous_pi fun i => (p.good i).cv))
lemma cy (p : Problem S) (s : S) : Continuous (Y p s) :=
  (continuous_apply s).comp ((cont p.q).comp (continuous_pi fun i => (p.good i).cw))

lemma entry [Nonempty S] {t : ℝ} (lt : b.lo ≤ t) (h : ∀ i, 0 ≤ X p i t) :
    ∃ a ∈ Icc b.lo t, (∃ i, X p i a = 0) ∧ ∀ i k, k ∈ Icc a t → 0 ≤ X p i k := by
  obtain ⟨i⟩ := ‹Nonempty S›
  obtain ⟨a,ha,⟨j,_,hj⟩,pos⟩ := Kernel.hit (X p) (cx p) lt
    ⟨i,Finset.mem_univ _,negative p.q (v_short b) i⟩ h
  exact ⟨a,ha,⟨j,hj⟩,fun s => pos s (Finset.mem_univ _)⟩

theorem stationary {l u : ℝ} (lu : l ≤ u)
    (hx : ∀ i k, k ∈ Icc l u → 0 ≤ X p i k) (hy : ∀ i k, k ∈ Icc l u → 0 ≤ Y p i k)
    (lx : ∃ i, X p i l = 0) (uy : ∃ i, Y p i u = 0) : ExistsMiddle p :=
  lemma12_I ⟨l,u,X p,Y p,lu,fun s k _ => recV p.q (fun i => p.v i k) s,
    fun s k _ => recV p.q (fun i => p.w i k) s,hx,hy,lx,uy⟩

/-- When the static participation intervals intersect, the construction
works for an arbitrary number of states. -/
theorem overlap [Nonempty S] (h : ∀ i j, b.a i ≤ b.b j) : ExistsMiddle p := by
  obtain ⟨i,_,m⟩ := Finset.exists_max_image Finset.univ b.a Finset.univ_nonempty
  have px : ∀ k, b.a i ≤ k → ∀ s, 0 ≤ X p s k :=
    fun k hk => positive p.q (fun j => v_sign b j ((m j (Finset.mem_univ _)).trans hk))
  have py : ∀ k, k ≤ b.a i → ∀ s, 0 ≤ Y p s k :=
    fun k hk => positive p.q (fun j => w_sign b j (hk.trans (h i j)))
  obtain ⟨l,hl,lx,x⟩ := entry b (b.order i).1.le (px _ le_rfl)
  have hh := (b.order i).2.1.trans (b.order i).2.2
  obtain ⟨z,hz,⟨j,_,hj⟩,y⟩ := Kernel.hit (fun i k => Y p i (-k))
    (fun s => (cy p s).comp continuous_id.neg) (neg_le_neg hh.le)
    ⟨i,Finset.mem_univ _,by simpa only [neg_neg] using negative p.q (w_short b) i⟩
    (fun s => by simpa only [neg_neg] using py _ le_rfl s)
  have hle : b.a i ≤ -z := by linarith [hz.2]
  refine stationary (p := p) (hl.2.trans hle) ?_ ?_ lx ⟨j,hj⟩
  · intro s k hk
    rcases le_total k (b.a i) with h|h
    · exact x s k ⟨hk.1,h⟩
    · exact px k h s
  · intro s k hk
    rcases le_total k (b.a i) with h|h
    · exact py k h s
    · simpa only [neg_neg] using y s (Finset.mem_univ _) (-k) ⟨by linarith [hk.2],neg_le_neg h⟩

def mix (i : S) (x y : ℝ) (s : S) : ℝ := if s = i then x else y

@[simp] lemma mix_self (i : S) (x y : ℝ) : mix i x y i = x := if_pos rfl
@[simp] lemma mix_eq (i : S) (y : ℝ) (s : S) : mix i y y s = y := by simp [mix]
lemma mix_other {i s : S} (e : s ≠ i) (x y : ℝ) : mix i x y s = y := if_neg e

def valAt (q : Kernel S) (f : S → ℝ → ℝ) (i : S) (x y : ℝ) :=
  V q (fun s => f s (mix i x y s))

theorem joint {T : Type*} [TopologicalSpace T] {x y : T → ℝ} (q : Kernel S)
    {f : S → ℝ → ℝ} (hf : ∀ s, Continuous (f s))
    (i j : S) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => valAt q f i (x t) (y t) j) := by
  apply (continuous_apply j).comp
  apply (cont q).comp
  apply continuous_pi
  intro s
  apply (hf s).comp
  by_cases e : s = i
  · subst s; simpa only [mix_self] using hx
  · simpa only [mix_other e] using hy

theorem strict_i (i : S) {x y : ℝ} (lt : x < y) (hi : y ≤ b.a i) (t : ℝ) :
    valAt p.q p.v i x t i < valAt p.q p.v i y t i := by
  have vy : p.v i y ≤ 0 := by
    rcases hi.eq_or_lt with e|h
    · rw [e,b.left]
    exact ((p.good i).mv _ _ h (b.left i).le).le.trans (b.left i).le
  have h := (p.good i).mv _ _ lt vy
  apply Values.strict
  · intro s
    by_cases e : s = i
    · subst s; simpa only [mix_self] using h.le
    · rw [mix_other e,mix_other e]
  · simpa only [mix_self] using h

end MarkovEquilibrium.Revision.Pair
