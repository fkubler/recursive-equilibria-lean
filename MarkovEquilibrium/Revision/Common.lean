import MarkovEquilibrium.Revision.Intervals
import MarkovEquilibrium.Revision.Sweep

/-!
Appendix C.1, Theorem 5(c) and the general consistency formulation of
Lemma 10. Both incoming and outgoing ratio conventions are used. A value
function of the incoming ratio at shock s is constant off the interval
at the corresponding endpoint value.
-/
noncomputable section
namespace MarkovEquilibrium.Revision
open Set TwoAcyclic TwoPath Model Classical
variable {S J : Type*} [Fintype S]

namespace Sweep
variable (q : Kernel S) (a b : S → ℝ)

def L (s : S) := clamp (a s) (b s)

lemma reach (ab : ∀ s, a s ≤ b s) :
    ∃ F : Finset ℝ, ∀ s k, L a b s k = k ∨ L a b s k ∈ F := by
  refine ⟨Finset.univ.image a ∪ Finset.univ.image b, ?_⟩
  intro s k
  rcases lt_trichotomy (L a b s k) k with hd | e | hu
  · right
    exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,
      (clamp_down (ab s) hd).symm⟩))
  · exact Or.inl e
  · right
    exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,
      (clamp_up hu).symm⟩))

def Recurs (g W : S → ℝ → ℝ) : Prop :=
  ∀ s k, W s k = g s (L a b s k) + q.Q s (fun t => W t (L a b s k))

theorem solution [Nonempty S] (ab : ∀ s, a s ≤ b s) (g : S → ℝ → ℝ)
    (cg : ∀ s, Continuous (g s)) :
    ∃ W : S → ℝ → ℝ, Recurs q a b g W ∧ ∀ s, Continuous (W s) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have bounds (s : S) (k : ℝ) : L a b s k ∈ Icc (a i) (b j) := by
    have h := clamp_mem (ab s) k
    exact ⟨(hi s (Finset.mem_univ _)).trans h.1,h.2.trans (hj s (Finset.mem_univ _))⟩
  obtain ⟨Y,cy,hy⟩ := q.value g (L a b) cg (fun s => clamp_continuous _ _) bounds
  exact ⟨fun s k => Y s (L a b s k), fun s k => hy s (L a b s k),
    fun s => (cy s).comp (clamp_continuous (a s) (b s))⟩

/-- The Bellman equation enforces continuity even if the supplied
consistency certificate assumed only bounded functions on range. -/
theorem continuous [Nonempty S] (ab : ∀ s, a s ≤ b s) (g : S → ℝ → ℝ)
    (cg : ∀ s, Continuous (g s)) (W : S → ℝ → ℝ) (hw : Recurs q a b g W) :
    ∀ s, Continuous (W s) := by
  obtain ⟨V,hv,cv⟩ := solution q a b ab g cg
  have e : W = V := funext fun s => funext fun k =>
    q.compare_eq _ W V g univ (fun _ _ _ => mem_univ _) (reach a b ab)
      (fun i x _ => hw i x) (fun i x _ => hv i x) s k (mem_univ _)
  exact e.symm ▸ cv

end Sweep

variable (d : TwoSharing.Economy S)
def kernel (row : ∀ s, ∑ t, d.P s t = 1) : Sweep.Kernel S where
  β := d.β
  P := d.P
  pos := d.hβ
  lt := d.hβ'
  nn := d.hp
  row := fun s => (row s).le

namespace Sweep
variable (row : ∀ s, ∑ t, d.P s t = 1) (a b : S → ℝ)

/-- (101) and (102), parameterized by incoming ratios. The original
range convention is recovered by replacing W by Z composed with L. -/
theorem bands [Nonempty S] (ab : ∀ s, a s ≤ b s)
    (X Y : S → ℝ → ℝ) (hx : Recurs (kernel d row) a b d.g₁ X)
    (hy : Recurs (kernel d row) a b d.g₂ Y)
    (px : ∀ s k, 0 ≤ X s k) (py : ∀ s k, 0 ≤ Y s k)
    (zx : ∀ s, X s (a s) = 0) (zy : ∀ s, Y s (b s) = 0) :
    ∃ B : S → Band, (∀ s, d.data.Solves s B) ∧
      (∀ s, (B s).a = a s) ∧ (∀ s, (B s).b = b s) := by
  have gap (s : S) : a s < b s := by
    have ea : L a b s (a s) = a s := clamp_fixed ⟨le_rfl,ab s⟩
    have eb : L a b s (b s) = b s := clamp_fixed ⟨ab s,le_rfl⟩
    have next (W : S → ℝ → ℝ) (p : ∀ i x, 0 ≤ W i x) (k : ℝ) :
        0 ≤ (kernel d row).Q s (fun t => W t k) :=
      mul_nonneg d.hβ.le (Finset.sum_nonneg fun t _ => mul_nonneg (d.hp _ _) (p _ _))
    have h₁ := hx s (a s)
    have h₂ := hy s (b s)
    rw [ea,zx] at h₁
    rw [eb,zy] at h₂
    exact d.separate s _ _ (by linarith only [h₁,next X px (a s)])
      (by linarith only [h₂,next Y py (b s)])
  have fixed (g W : S → ℝ → ℝ) (h : Recurs (kernel d row) a b g W) (s : S) (k : ℝ) :
      W s (L a b s k) = W s k := by
    have idm : L a b s (L a b s k) = L a b s k := clamp_fixed (clamp_mem (ab s) _)
    exact (h s _).trans (by rw [idm]; exact (h s k).symm)
  let B := fun s => (⟨a s,b s,gap s,X s,Y s,
    continuous _ _ _ ab _ d.cont_g₁ X hx s, continuous _ _ _ ab _ d.cont_g₂ Y hy s,
    px s,py s,zx s,zy s,fixed _ X hx s, fixed _ Y hy s⟩ : Band)
  exact ⟨B,fun s => ⟨hx s,hy s⟩,fun _ => rfl,fun _ => rfl⟩

end Sweep

open Sweep Statements in
/-- Lemma 10 in the current-ratio convention of (101)-(102). The assumptions
on Z are imposed only on the interval, and no continuity is required. -/
theorem lemma10_consistent [Countable J] [TopologicalSpace S] [DiscreteTopology S]
    (M : Economy Bool S) (T : EventTree M J)
    (a b : S → ℝ) (ab : ∀ s, a s ≤ b s)
    (Z₁ Z₂ : S → ℝ → ℝ)
    (nz : ∀ s, ∀ k ∈ Icc (a s) (b s), 0 ≤ Z₁ s k ∧ 0 ≤ Z₂ s k)
    (eq : ∀ s, ∀ k ∈ Icc (a s) (b s),
      Z₁ s k = (econ M).g₁ s k + M.beta * ∑ t, M.transition s t * Z₁ t (L a b t k) ∧
      Z₂ s k = (econ M).g₂ s k + M.beta * ∑ t, M.transition s t * Z₂ t (L a b t k))
    (comp : ∀ s k, (k < L a b s k → Z₁ s (L a b s k) = 0) ∧
      (L a b s k < k → Z₂ s (L a b s k) = 0)) :
    ∃ B : S → Band, (∀ s, (B s).a = a s ∧ (B s).b = b s) ∧
      ∃ z, PaperCE.Equilibrium M T z ∧ Represents M T (policy M B) z ∧
        SupportBound M T z (2 * Fintype.card S - 1) ∧
        ((∃ k, ∀ s, k ∈ Icc (a s) (b s)) → SupportBound M T z (Fintype.card S)) := by
  letI : Nonempty S := ⟨T.shock T.root⟩
  have mem (s : S) (k : ℝ) : L a b s k ∈ Icc (a s) (b s) := clamp_mem (ab s) k
  have zx (s : S) : Z₁ s (L a b s (a s)) = 0 := by
    have h : a s - 1 < L a b s (a s-1) := (sub_one_lt _).trans_le (mem s _).1
    rw [show L a b s (a s) = a s from clamp_fixed ⟨le_rfl,ab s⟩,← clamp_up h]
    exact (comp s _).1 h
  have zy (s : S) : Z₂ s (L a b s (b s)) = 0 := by
    have h : L a b s (b s+1) < b s + 1 := (mem s _).2.trans_lt (lt_add_one _)
    rw [show L a b s (b s) = b s from clamp_fixed ⟨ab s,le_rfl⟩,← clamp_down (ab s) h]
    exact (comp s _).2 h
  obtain ⟨B,sol,ha,hb⟩ := bands (econ M) M.transition_sum a b ab
    (fun s k => Z₁ s (L a b s k)) (fun s k => Z₂ s (L a b s k))
    (fun s k => (eq s _ (mem s k)).1) (fun s k => (eq s _ (mem s k)).2)
    (fun s k => (nz s _ (mem s k)).1) (fun s k => (nz s _ (mem s k)).2) zx zy
  obtain ⟨z,hz,hr,hs,hc⟩ := lemma10 M T B sol
  exact ⟨B,fun s => ⟨ha s,hb s⟩,z,hz,hr,hs,by simpa only [ha,hb] using hc⟩

namespace Sweep
variable (row : ∀ s, ∑ t, d.P s t = 1) [Nonempty S]

/-- Strict common shortfall witnesses for the two sweeps. -/
theorem short (u : ℝ) :
    (∃ l ≤ u, ∀ s, d.g₁ s l < 0) ∧ (∃ r ≥ u, ∀ s, d.g₂ s r < 0) := by
  choose x hx using fun s => d.data.short₁ s 0
  choose y hy using fun s => d.data.short₂ s 0
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  refine ⟨⟨min (x i) u,min_le_right _ _,?_⟩,⟨max (y j) u,le_max_right _ _,?_⟩⟩
  · intro s
    have h : d.c₁ s (x s) - d.e₁ s < 0 :=
      neg_of_mul_neg_right (hx s) (d.mu₁ _ _).le
    exact mul_neg_of_pos_of_neg (d.mu₁ _ _) (lt_of_le_of_lt (sub_le_sub_right
      ((d.strict_c s).monotone ((min_le_left _ _).trans (hi s (Finset.mem_univ _)))) _) h)
  · intro s
    have h : d.c₂ s (y s) - d.e₂ s < 0 :=
      neg_of_mul_neg_right (hy s) (d.mu₂ _ _).le
    apply mul_neg_of_pos_of_neg (d.mu₂ _ _)
    have he := (d.strict_c s).monotone ((hj s (Finset.mem_univ _)).trans (le_max_left _ u))
    unfold TwoSharing.Economy.c₂ at *
    linarith

def Starts (q : Kernel S) (g : S → ℝ → ℝ) (u : ℝ) : Prop :=
  ∃ w : S → ℝ, (∀ s, w s = g s u + q.Q s w) ∧ ∀ s, 0 ≤ w s

/-- Both sweeps, with the opposite household's recursion extended by
contraction to every inherited ratio. -/
theorem both {u : ℝ}
    (h₁ : Starts (kernel d row) d.g₁ u) (h₂ : Starts (kernel d row) d.g₂ u) :
    ∃ (a b : S → ℝ) (X Y : S → ℝ → ℝ),
      (∀ s, a s ≤ u) ∧ (∀ s, u ≤ b s) ∧
      Recurs (kernel d row) a b d.g₁ X ∧ Recurs (kernel d row) a b d.g₂ Y ∧
      (∀ s k, k ≤ u → 0 ≤ X s k) ∧ (∀ s k, u ≤ k → 0 ≤ Y s k) ∧
      (∀ s, X s (a s) = 0) ∧ (∀ s, Y s (b s) = 0) := by
  obtain ⟨⟨l,lu,hl⟩,⟨r,ur,hr⟩⟩ := short d u
  let q := kernel d row
  obtain ⟨a,ha,V,pv,zv,hv⟩ := q.lemma11 _ d.cont_g₁ lu hl h₁
  let g := fun s k => d.g₂ s (-k)
  have gg : ∀ s k, g s (-k) = d.g₂ s k := by simp [g]
  have h' : Starts q g (-u) := by
    unfold Starts
    simp_rw [gg]
    exact h₂
  obtain ⟨c,hc,W,pw,zw,hw⟩ := q.lemma11 g (fun s => (d.cont_g₂ s).comp continuous_neg)
    (neg_le_neg ur) (fun s => by rw [gg]; exact hr s) h'
  let b := fun s => -c s
  have hb : ∀ s, u ≤ b s := fun s => by unfold b; linarith [hc s]
  have ab : ∀ s, a s ≤ b s := fun s => (ha s).trans (hb s)
  obtain ⟨X,hx,_⟩ := solution q a b ab _ d.cont_g₁
  obtain ⟨Y,hy,_⟩ := solution q a b ab _ d.cont_g₂
  have lower (s : S) (k : ℝ) (hk : k ≤ u) : L a b s k = max (a s) k := by
    rw [L,clamp,min_eq_right (hk.trans (hb s))]
  have upper (s : S) (k : ℝ) (hk : u ≤ k) : L a b s k = min (b s) k := by
    rw [L,clamp,max_eq_right (le_min (ab s) ((ha s).trans hk))]
  have xl : ∀ s, ∀ k ∈ Iic u, X s k = V s k := by
    apply q.compare_eq (L a b) X V d.g₁ _ _ (reach a b ab) (fun s k _ => hx s k)
    · intro s k hk
      rw [lower _ _ hk]
      exact hv s k hk
    · intro s k hk
      rw [lower _ _ hk]
      exact max_le (ha s) hk
  have yu : ∀ s, ∀ k ∈ Ici u, Y s k = W s (-k) := by
    apply q.compare_eq (L a b) Y (fun s k => W s (-k)) d.g₂ _ _ (reach a b ab) (fun s k _ => hy s k)
    · intro s k hk
      rw [upper _ _ hk]
      have he : max (c s) (-k) = -(min (b s) k) := by
        unfold b
        rcases le_total (-c s) k with h|h
        · rw [min_eq_left h,max_eq_left (by linarith),neg_neg]
        · rw [min_eq_right h,max_eq_right (by linarith)]
      have h := hw s (-k) (neg_le_neg hk)
      rw [he,gg] at h
      exact h
    · intro s k hk
      rw [upper _ _ hk]
      exact le_min (hb s) hk
  refine ⟨a,b,X,Y,ha,hb,hx,hy,?_,?_,?_,?_⟩
  · intro s k hk
    rw [xl _ _ hk]
    exact pv s k hk
  · intro s k hk
    rw [yu _ _ hk]
    exact pw s _ (neg_le_neg hk)
  · intro s
    rw [xl _ _ (ha s)]
    exact zv _ _ le_rfl
  · intro s
    rw [yu _ _ (hb s)]
    exact zw _ _ (by simp [b])

include row in
/-- Under the common static floor condition it suffices to check the sign
of current surpluses on the half-line where the other household adjusts. -/
theorem static_bands {u : ℝ}
    (h : ∀ s, d.e₁ s ≤ d.c₁ s u ∧ d.e₂ s ≤ d.c₂ s u) :
    ∃ B : S → Band, (∀ s, d.data.Solves s B) ∧ ∀ s, u ∈ Icc (B s).a (B s).b := by
  let q := kernel d row
  have g₁ (s : S) {k : ℝ} (hk : u ≤ k) : 0 ≤ d.g₁ s k :=
    mul_nonneg (d.mu₁ s k).le (sub_nonneg.mpr ((h s).1.trans ((d.strict_c s).monotone hk)))
  have g₂ (s : S) {k : ℝ} (hk : k ≤ u) : 0 ≤ d.g₂ s k :=
    mul_nonneg (d.mu₂ s k).le (sub_nonneg.mpr
      ((h s).2.trans (sub_le_sub_left ((d.strict_c s).monotone hk) _)))
  obtain ⟨a,b,X,Y,ha,hb,hx,hy,px,py,zx,zy⟩ := both d row (u := u)
    (q.start_nonneg _ d.cont_g₁ fun s => g₁ s le_rfl)
    (q.start_nonneg _ d.cont_g₂ fun s => g₂ s le_rfl)
  have ab : ∀ s, a s ≤ b s := fun s => (ha s).trans (hb s)
  have up : ∀ s, MapsTo (L a b s) (Ici u) (Ici u) := fun s _ hk =>
    le_max_of_le_right (le_min (hb s) hk)
  have down : ∀ s, MapsTo (L a b s) (Iic u) (Iic u) := fun s _ hk =>
    max_le (ha s) ((min_le_right _ _).trans hk)
  have allX (s : S) (k : ℝ) : 0 ≤ X s k := by
    rcases le_total k u with hk | hk
    · exact px s k hk
    exact q.compare_zero _ X _ up (reach a b ab)
      (fun i x he => (le_add_of_nonneg_left (g₁ i (up i he))).trans_eq (hx i x).symm) s k hk
  have allY (s : S) (k : ℝ) : 0 ≤ Y s k := by
    rcases le_total u k with hk | hk
    · exact py s k hk
    exact q.compare_zero _ Y _ down (reach a b ab)
      (fun i x he => (le_add_of_nonneg_left (g₂ i (down i he))).trans_eq (hy i x).symm) s k hk
  obtain ⟨B,sol,ea,eb⟩ := bands d row a b ab X Y hx hy allX allY zx zy
  exact ⟨B,sol,fun s => by rw [ea,eb]; exact ⟨ha s,hb s⟩⟩

end Sweep

/-- Theorem 5(c), for every initial shock and division of pledgeable income. -/
theorem theorem5c [Countable J] [TopologicalSpace S] [DiscreteTopology S]
    (M : Economy Bool S) (T : EventTree M J)
    (h : ∃ k, ∀ s, M.floor false s ≤ (econ M).c₁ s k ∧ M.floor true s ≤ (econ M).c₂ s k) :
    FiniteMarkov M T (Fintype.card S) := by
  letI : Nonempty S := ⟨T.shock T.root⟩
  obtain ⟨k,hk⟩ := h
  obtain ⟨B,sol,common⟩ := Sweep.static_bands (econ M) M.transition_sum (u := k) hk
  exact finite_of_common M T B sol ⟨k,common⟩

end MarkovEquilibrium.Revision
