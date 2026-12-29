import Mathlib

/-!
Appendix C.1, Lemma 11. A substochastic matrix allows states removed by
the sweep to be represented by zero rows. No nonsingularity or continuity
hypothesis on the inverse of I - Q is needed.
-/
noncomputable section
namespace MarkovEquilibrium.Revision.Sweep
open Set Classical
open scoped NNReal

structure Kernel (S : Type*) [Fintype S] where
  β : ℝ
  P : S → S → ℝ
  pos : 0 < β
  lt : β < 1
  nn : ∀ s t, 0 ≤ P s t
  row : ∀ s, ∑ t, P s t ≤ 1

namespace Kernel
variable {S : Type*} [Fintype S] (q : Kernel S)

def Q (s : S) (v : S → ℝ) := q.β * ∑ t, q.P s t * v t

lemma mono (s : S) {v w : S → ℝ} (h : ∀ t, v t ≤ w t) : q.Q s v ≤ q.Q s w :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _ =>
    mul_le_mul_of_nonneg_left (h t) (q.nn s t))) q.pos.le

lemma sub (s : S) (v w : S → ℝ) : q.Q s (fun t => v t - w t) = q.Q s v - q.Q s w := by
  simp only [Q, mul_sub, Finset.sum_sub_distrib]

lemma lower (s : S) {v : S → ℝ} {c : ℝ} (hc : c < 0) (h : ∀ t, c ≤ v t) :
    c < q.Q s v := by
  apply lt_of_lt_of_le _ (q.mono s h)
  unfold Q
  rw [← Finset.sum_mul]
  have h₁ := mul_le_mul_of_nonpos_right (q.row s) hc.le
  have h₂ := mul_lt_mul_of_neg_right q.lt hc
  rw [one_mul] at h₁ h₂
  exact h₂.trans_le (mul_le_mul_of_nonneg_left h₁ q.pos.le)

lemma upper (s : S) {v : S → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ t, v t ≤ c) :
    q.Q s v ≤ q.β * c := by
  apply le_trans (q.mono s h)
  unfold Q
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right (q.row s) hc) q.pos.le

lemma distance (s : S) {v w : S → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ t, dist (v t) (w t) ≤ c) :
    dist (q.Q s v) (q.Q s w) ≤ q.β * c := by
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · rw [← q.sub]
    exact q.upper s hc fun t => (le_abs_self _).trans (by simpa only [Real.dist_eq] using h t)
  · rw [← q.sub]
    exact q.upper s hc fun t => (le_abs_self _).trans (by simpa [Real.dist_eq,abs_sub_comm] using h t)

/-- A discounted recursion on current ratios always has a continuous solution
when the update maps have a common compact range. -/
theorem value (g L : S → ℝ → ℝ) (cg : ∀ s, Continuous (g s))
    (cL : ∀ s, Continuous (L s)) {l u : ℝ} (bounds : ∀ s k, L s k ∈ Icc l u) :
    ∃ Y : S → ℝ → ℝ, (∀ s, Continuous (Y s)) ∧
      ∀ s k, Y s k = g s k + q.Q s (fun t => Y t (L t k)) := by
  let I := ↥(Icc l u)
  let m : S → ℝ → I := fun s k => ⟨L s k, bounds s k⟩
  have cm : ∀ s, Continuous (m s) := fun s => (cL s).subtype_mk _
  let R := fun (X : S → C(I,ℝ)) (s : S) (k : ℝ) =>
    g s k + q.Q s (fun t => X t (m t k))
  have cr (X : S → C(I,ℝ)) (s : S) : Continuous (R X s) :=
    (cg s).add (continuous_const.mul (continuous_finset_sum _ fun t _ =>
      continuous_const.mul ((X t).continuous.comp (cm t))))
  let F : (S → C(I,ℝ)) → (S → C(I,ℝ)) := fun X s =>
    ⟨fun k => R X s k.val, (cr X s).comp continuous_subtype_val⟩
  let b : ℝ≥0 := ⟨q.β, q.pos.le⟩
  have con : ContractingWith b F := by
    refine ⟨q.lt, LipschitzWith.of_dist_le_mul ?_⟩
    intro X Y
    change dist (F X) (F Y) ≤ q.β * dist X Y
    apply (dist_pi_le_iff (mul_nonneg q.pos.le dist_nonneg)).mpr
    intro s
    apply (ContinuousMap.dist_le (mul_nonneg q.pos.le dist_nonneg)).mpr
    intro k
    change dist (R X s k.val) (R Y s k.val) ≤ _
    unfold R
    rw [dist_add_left]
    apply q.distance s dist_nonneg
    intro t
    exact (ContinuousMap.dist_apply_le_dist _).trans (dist_le_pi_dist X Y t)
  let X := con.fixedPoint F
  have fix : F X = X := con.fixedPoint_isFixedPt
  refine ⟨R X, cr X, ?_⟩
  intro s k
  have ht (t : S) : R X t (L t k) = X t (m t k) :=
    congrArg (fun Z : S → C(I,ℝ) => Z t (m t k)) fix
  simp_rw [ht]
  rfl

theorem nonnegative {v : S → ℝ} (h : ∀ s, q.Q s v ≤ v s) (i : S) : 0 ≤ v i := by
  letI : Nonempty S := ⟨i⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  by_contra! hi
  exact (not_lt.mpr (h j)) (q.lower j ((hj i (Finset.mem_univ _)).trans_lt hi)
    (fun t => hj t (Finset.mem_univ _)))

def kill (A : Finset S) : Kernel S where
  β := q.β
  P := fun s t => if s ∈ A then q.P s t else 0
  pos := q.pos
  lt := q.lt
  nn := by
    intro s t
    split
    · exact q.nn _ _
    · exact le_rfl
  row := by
    intro s
    by_cases h : s ∈ A
    · simpa [h] using q.row s
    · simp [h]

/-- Values with continuation killed outside the active set. -/
def Active (A : Finset S) (g : S → ℝ → ℝ) (k : ℝ) (v : S → ℝ) : Prop :=
  ∀ s, v s = if s ∈ A then g s k + q.Q s v else 0

theorem unique {A : Finset S} {g : S → ℝ → ℝ} {k : ℝ} {v w : S → ℝ}
    (hv : q.Active A g k v) (hw : q.Active A g k w) : v = w := by
  have le (x y : S → ℝ) (hx : q.Active A g k x) (hy : q.Active A g k y) (i : S) :
      y i ≤ x i := by
    apply sub_nonneg.mp
    apply (q.kill A).nonnegative (v := fun t => x t - y t) _ i
    intro s
    change (q.kill A).Q s (fun t => x t - y t) ≤ x s - y s
    rw [(q.kill A).sub, hx s, hy s]
    by_cases h : s ∈ A <;> simp [h,Q,kill]
  exact funext fun i => le_antisymm (le w v hw hv i) (le v w hv hw i)

theorem active_values (A : Finset S) (g : S → ℝ → ℝ) (cg : ∀ s, Continuous (g s))
    {l u : ℝ} (lu : l ≤ u) :
    ∃ Y : S → ℝ → ℝ, (∀ s, Continuous (Y s)) ∧
      ∀ k ∈ Icc l u, q.Active A g k (fun t => Y t k) := by
  let f := fun s k => if s ∈ A then g s k else 0
  have cf : ∀ s, Continuous (f s) := by
    intro s
    by_cases hs : s ∈ A
    · simpa [f,hs] using cg s
    · simp [f,hs,continuous_const]
  obtain ⟨Y,cY,hY⟩ := (q.kill A).value f (fun _ x => max l (min u x)) cf
    (fun _ => continuous_const.max (continuous_const.min continuous_id'))
    (l := l) (u := u) (fun _ _ => ⟨le_max_left _ _,max_le lu (min_le_left _ _)⟩)
  refine ⟨Y,cY,?_⟩
  intro k hk s
  have h := hY s k
  rw [min_eq_right hk.2, max_eq_right hk.1] at h
  by_cases hs : s ∈ A <;> simpa [Q,f,kill,hs] using h

/-- If all current flows are negative, at least one active value must be
strictly negative. No restriction on values away from this ratio is used. -/
theorem shortfall {A : Finset S} {g : S → ℝ → ℝ} {l : ℝ} {v : S → ℝ}
    (ne : A.Nonempty) (hl : ∀ s, g s l < 0) (hv : q.Active A g l v) :
    ∃ s ∈ A, v s < 0 := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image A v ne
  refine ⟨i,hi,?_⟩
  by_contra! hn
  have b : ∀ t, v t ≤ v i := by
    intro t
    by_cases ht : t ∈ A
    · exact hmax t ht
    rw [hv t,if_neg ht]
    exact hn
  have hu := (q.upper i hn b).trans (mul_le_of_le_one_left hn q.lt.le)
  have he := hv i
  rw [if_pos hi] at he
  linarith [hl i]

omit [Fintype S] in
/-- Last nonpositive coordinate before the current stage of the sweep.
Several coordinates may reach zero at once. -/
theorem hit {A : Finset S} (Y : S → ℝ → ℝ) (cy : ∀ s, Continuous (Y s))
    {l u : ℝ} (lu : l ≤ u) (left : ∃ s ∈ A, Y s l < 0) (right : ∀ s, 0 ≤ Y s u) :
    ∃ x ∈ Icc l u, (∃ s ∈ A, Y s x = 0) ∧
      (∀ s ∈ A, ∀ k ∈ Icc x u, 0 ≤ Y s k) := by
  let Z := ⋃ s ∈ A, {k | Y s k ≤ 0}
  have hz : IsClosed Z := isClosed_biUnion_finset fun s _ => isClosed_le (cy s) continuous_const
  obtain ⟨j,hj,neg⟩ := left
  have start : l ∈ Icc l u ∩ Z :=
    ⟨⟨le_rfl,lu⟩,mem_iUnion₂.mpr ⟨j,hj,neg.le⟩⟩
  obtain ⟨x,⟨hx,hz'⟩,hmax⟩ := (isCompact_Icc.inter_right hz).exists_isGreatest ⟨l,start⟩
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hz'
  have pos : ∀ s ∈ A, ∀ k ∈ Icc x u, 0 ≤ Y s k := by
    intro s hs k hk
    by_contra! hn
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hk.2 (cy s).continuousOn
      (show (0:ℝ) ∈ Icc (Y s k) (Y s u) from ⟨hn.le,right s⟩)
    have ht'' : t ≤ x := hmax ⟨⟨hx.1.trans (hk.1.trans ht.1),ht.2⟩,
      mem_iUnion₂.mpr ⟨s,hs,ht'.le⟩⟩
    exact hn.ne (by rwa [le_antisymm ht.1 (ht''.trans hk.1)])
  exact ⟨x,hx,⟨i,hi,le_antisymm hi' (pos i hi x ⟨le_rfl,hx.2⟩)⟩,pos⟩

/-- The invariant retains both the recursion and the zero requirement at
equality. This is important when an entire set of states has the same endpoint. -/
def Swept (A : Finset S) (g : S → ℝ → ℝ) (u : ℝ) : Prop :=
  ∃ a : S → ℝ, (∀ s ∈ A, a s ≤ u) ∧ ∀ k ≤ u, ∃ v : S → ℝ, ∀ s,
    0 ≤ v s ∧ (s ∉ A → v s = 0) ∧
      (s ∈ A → k ≤ a s → v s = 0) ∧ (s ∈ A → a s ≤ k → v s = g s k + q.Q s v)

theorem sweep_stage (g : S → ℝ → ℝ) (cg : ∀ s, Continuous (g s))
    {l : ℝ} (neg : ∀ s, g s l < 0)
    (A : Finset S) (u : ℝ) (lu : l ≤ u)
    (start : ∃ w, q.Active A g u w ∧ ∀ s, 0 ≤ w s) : q.Swept A g u := by
  by_cases ne : A.Nonempty
  · obtain ⟨Y,cy,hy⟩ := q.active_values A g cg lu
    obtain ⟨w,hw,pw⟩ := start
    have ey : (fun t => Y t u) = w := q.unique (hy u ⟨lu,le_rfl⟩) hw
    have right : ∀ s, 0 ≤ Y s u := by
      intro s
      have es : Y s u = w s := congrFun ey s
      rw [es]
      exact pw s
    obtain ⟨x,hx,⟨i,hi,hi0⟩,pos⟩ := hit Y cy lu
      (q.shortfall ne neg (hy l ⟨le_rfl,lu⟩)) right
    have px (s : S) : 0 ≤ Y s x := by
      by_cases hs : s ∈ A
      · exact pos s hs x ⟨le_rfl,hx.2⟩
      have hz : Y s x = 0 := by simpa [hs] using hy x hx s
      exact hz.ge
    have ex : q.Active (A.erase i) g x (fun t => Y t x) := by
      intro s
      by_cases e : s = i
      · subst s
        simp [hi0]
      simpa [Finset.mem_erase,e] using (hy x hx s)
    obtain ⟨a,ha,recval⟩ := sweep_stage g cg neg (A.erase i) x hx.1 ⟨_,ex,px⟩
    let b := fun s => if s = i then x else a s
    have bx (s : S) (hs : s ∈ A) : b s ≤ x := by
      unfold b
      split
      · exact le_rfl
      · rename_i e
        exact ha s (Finset.mem_erase.mpr ⟨e,hs⟩)
    have tie (s : S) (hs : s ∈ A) (he : x ≤ b s) : Y s x = 0 := by
      by_cases e : s = i
      · rwa [e]
      obtain ⟨v,hv⟩ := recval x le_rfl
      have ev : q.Active (A.erase i) g x v := by
        intro t
        split
        · rename_i ht
          exact (hv t).2.2.2 ht (ha t ht)
        · exact (hv t).2.1 (by assumption)
      exact (congrFun (q.unique ex ev) s).trans
        ((hv s).2.2.1 (Finset.mem_erase.mpr ⟨e,hs⟩) (by simpa [b,e] using he))
    refine ⟨b, fun s hs => (bx s hs).trans hx.2, ?_⟩
    intro k hk
    rcases lt_or_ge k x with lt | ge
    · obtain ⟨v,hv⟩ := recval k lt.le
      refine ⟨v, ?_⟩
      intro s
      refine ⟨(hv s).1, fun hs => (hv s).2.1 (fun h => hs (Finset.mem_erase.mp h).2), ?_, ?_⟩
      · intro hs he
        by_cases e : s = i
        · exact (hv s).2.1 (by simp [e])
        exact (hv s).2.2.1 (Finset.mem_erase.mpr ⟨e,hs⟩) (by simpa [b,e] using he)
      · intro hs he
        have e : s ≠ i := fun e => (not_le.mpr lt) (by simpa [b,e] using he)
        exact (hv s).2.2.2 (Finset.mem_erase.mpr ⟨e,hs⟩) (by simpa [b,e] using he)
    · refine ⟨fun t => Y t k, ?_⟩
      intro s
      have he := hy k ⟨hx.1.trans ge,hk⟩ s
      change Y s k = _ at he
      by_cases hs : s ∈ A
      · rw [if_pos hs] at he
        refine ⟨pos s hs k ⟨ge,hk⟩, fun h => (h hs).elim, ?_, fun _ _ => he⟩
        intro _ h
        have ke := le_antisymm (h.trans (bx s hs)) ge
        exact ke.symm ▸ tie s hs (ge.trans h)
      · rw [if_neg hs] at he
        exact ⟨he.ge, fun _ => he, fun h => (hs h).elim, fun h => (hs h).elim⟩
  · refine ⟨fun _ => u, fun _ _ => le_rfl, fun k _ => ⟨fun _ => 0, fun s => ?_⟩⟩
    exact ⟨le_rfl, fun _ => rfl, fun h => (ne ⟨s,h⟩).elim, fun h => (ne ⟨s,h⟩).elim⟩
termination_by A.card
decreasing_by exact Finset.card_erase_lt_of_mem hi

/-- Lemma 11, expressed in inherited-ratio coordinates. Each removed state
is assigned zero until its threshold. At the threshold the full (101)
equation still holds. Reflection gives the upper sweep. -/
theorem lemma11 (g : S → ℝ → ℝ) (cg : ∀ s, Continuous (g s))
    {l u : ℝ} (lu : l ≤ u) (neg : ∀ s, g s l < 0)
    (start : ∃ w : S → ℝ, (∀ s, w s = g s u + q.Q s w) ∧ ∀ s, 0 ≤ w s) :
    ∃ a : S → ℝ, (∀ s, a s ≤ u) ∧ ∃ W : S → ℝ → ℝ,
      (∀ s k, k ≤ u → 0 ≤ W s k) ∧ (∀ s k, k ≤ a s → W s k = 0) ∧
      ∀ s k, k ≤ u → W s k = g s (max (a s) k) + q.Q s (fun t => W t (max (a s) k)) := by
  obtain ⟨w,hw,pw⟩ := start
  obtain ⟨a,ha,vals⟩ := q.sweep_stage g cg neg Finset.univ u lu
    ⟨w,fun s => by simpa using hw s,pw⟩
  have hu : ∀ s, a s ≤ u := fun s => ha s (Finset.mem_univ _)
  let W := fun s k => (vals (min k u) (min_le_right _ _)).choose s
  have valid (s : S) {k : ℝ} (hk : k ≤ u) : 0 ≤ W s k ∧ (k ≤ a s → W s k = 0) ∧
      (a s ≤ k → W s k = g s k + q.Q s (fun t => W t k)) := by
    have h := (vals (min k u) (min_le_right _ _)).choose_spec s
    refine ⟨h.1, fun h' => h.2.2.1 (Finset.mem_univ _) ((min_le_left _ _).trans h'), ?_⟩
    intro h'
    have e := h.2.2.2 (Finset.mem_univ _) (le_min h' (hu s))
    exact e.trans (congrArg (fun y => g s y + q.Q s (fun t => W t k)) (min_eq_left hk))
  have zero : ∀ s k, k ≤ a s → W s k = 0 :=
    fun s _ h => (valid s (h.trans (hu s))).2.1 h
  refine ⟨a,hu,W,fun s _ h => (valid s h).1,zero,?_⟩
  intro s k hk
  rw [← (valid s (max_le (hu s) hk)).2.2 (le_max_left _ _)]
  rcases le_total (a s) k with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h, zero s k h, zero s (a s) le_rfl]


theorem start_nonneg (g : S → ℝ → ℝ) (cg : ∀ s, Continuous (g s))
    {u : ℝ} (h : ∀ s, 0 ≤ g s u) :
    ∃ w : S → ℝ, (∀ s, w s = g s u + q.Q s w) ∧ ∀ s, 0 ≤ w s := by
  obtain ⟨Y,_,hy⟩ := q.value g (fun _ _ => u) cg (fun _ => continuous_const)
    (l := u) (u := u) (fun _ _ => ⟨le_rfl,le_rfl⟩)
  refine ⟨fun s => Y s u,fun s => hy s u,q.nonnegative ?_⟩
  intro s
  exact (le_add_of_nonneg_left (h s)).trans_eq (hy s u).symm

/-- A comparison principle requiring only a finite set of possible destinations
of strict moves. Values need not be continuous or globally bounded. -/
theorem compare_zero (L V : S → ℝ → ℝ) (D : Set ℝ)
    (maps : ∀ s, MapsTo (L s) D D)
    (reach : ∃ F : Finset ℝ, ∀ s k, L s k = k ∨ L s k ∈ F)
    (ineq : ∀ s, ∀ k ∈ D, q.Q s (fun t => V t (L s k)) ≤ V s k) :
    ∀ s, ∀ k ∈ D, 0 ≤ V s k := by
  intro s k hk
  obtain ⟨F,hF⟩ := reach
  let B := (insert k F).filter (fun x => x ∈ D)
  have hb : k ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hk⟩
  let f := fun p : S × ℝ => V p.1 p.2
  have hs : (s,k) ∈ Finset.univ ×ˢ B := Finset.mem_product.mpr ⟨Finset.mem_univ _,hb⟩
  obtain ⟨⟨i,x⟩,hix,hm⟩ := Finset.exists_min_image _ f ⟨_,hs⟩
  have hx : x ∈ B := (Finset.mem_product.mp hix).2
  have hd : x ∈ D := (Finset.mem_filter.mp hx).2
  have hi : L i x ∈ B := by
    rcases hF i x with h|h
    · rwa [h]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem h,maps i hd⟩
  by_contra! neg
  have h : V i x < 0 := (hm _ hs).trans_lt neg
  exact (not_lt.mpr (ineq i x hd)) (q.lower i h fun t =>
    hm (t,L i x) (Finset.mem_product.mpr ⟨Finset.mem_univ _,hi⟩))

theorem compare_eq (L V W g : S → ℝ → ℝ) (D : Set ℝ)
    (maps : ∀ s, MapsTo (L s) D D)
    (reach : ∃ F : Finset ℝ, ∀ s k, L s k = k ∨ L s k ∈ F)
    (hv : ∀ s, ∀ k ∈ D, V s k = g s (L s k) + q.Q s (fun t => V t (L s k)))
    (hw : ∀ s, ∀ k ∈ D, W s k = g s (L s k) + q.Q s (fun t => W t (L s k))) :
    ∀ s, ∀ k ∈ D, V s k = W s k := by
  have le (X Y : S → ℝ → ℝ)
      (hx : ∀ s, ∀ k ∈ D, X s k = g s (L s k) + q.Q s (fun t => X t (L s k)))
      (hy : ∀ s, ∀ k ∈ D, Y s k = g s (L s k) + q.Q s (fun t => Y t (L s k))) :
      ∀ s, ∀ k ∈ D, 0 ≤ X s k - Y s k := by
    apply q.compare_zero L (fun s k => X s k - Y s k) D maps reach
    intro s k hk
    rw [q.sub s (fun t => X t (L s k)) (fun t => Y t (L s k)),hx s k hk,hy s k hk]
    linarith
  intro s k hk
  exact le_antisymm (sub_nonneg.mp (le W V hw hv s k hk)) (sub_nonneg.mp (le V W hv hw s k hk))

end Kernel
end MarkovEquilibrium.Revision.Sweep
