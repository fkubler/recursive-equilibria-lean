import MarkovEquilibrium.Revision.Sweep

/-!
A finite-chain argument for Appendix C.1, Theorem 5(d). We use the
Poisson equation in place of stopping times. The stationary average is
obtained as the constant term of the equation. Strict positivity of this
average follows from the maximum principle and irreducibility.
-/
noncomputable section
namespace MarkovEquilibrium.Revision.Patient
open Classical Filter Set Sweep
open scoped Topology

variable {S : Type*} [Fintype S]

def Communicates (P : S → S → ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun s t => 0 < P s t) i j

structure Chain (S : Type*) [Fintype S] where
  anchor : S
  P : S → S → ℝ
  nn : ∀ i j, 0 ≤ P i j
  row : ∀ i, ∑ j, P i j = 1
  irr : Communicates P

namespace Chain
variable (p : Chain S)

def E : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun := fun x i => ∑ j, p.P i j * x j
  map_add' := by intro x y; ext i; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma E_const (c : ℝ) (s : S) : p.E (fun _ => c) s = c := by
  change ∑ t, p.P s t * c = _
  rw [← Finset.sum_mul,p.row,one_mul]

lemma mono {x y : S → ℝ} (h : ∀ s, x s ≤ y s) (i : S) : p.E x i ≤ p.E y i :=
  Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (p.nn i j))

lemma harmonic (x : S → ℝ) (h : ∀ i, x i ≤ p.E x i) : ∀ i j, x i = x j := by
  letI : Nonempty S := ⟨p.anchor⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have eq (i : S) : x i = x a := by
    have path := p.irr a i
    induction path with
    | refl => rfl
    | @tail i j _ hij ih =>
      refine le_antisymm (ha _ (Finset.mem_univ _)) (le_of_not_gt ?_)
      intro lt
      have he : p.E x i < p.E (fun _ => x a) i := by
        apply Finset.sum_lt_sum
        · exact fun t _ => mul_le_mul_of_nonneg_left (ha t (Finset.mem_univ _)) (p.nn _ _)
        · exact ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left lt hij⟩
      rw [p.E_const,← ih] at he
      exact (not_lt.mpr (h _)) he
  exact fun i j => (eq i).trans (eq j).symm

def A : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun := fun x i => x i - p.E x i + x p.anchor
  map_add' := by intro x y; ext i; simp only [map_add,Pi.add_apply]; ring
  map_smul' := by
    intro c x
    ext i
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

lemma inject : Function.Injective p.A := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he (i : S) : x i - p.E x i + x p.anchor = 0 := congrFun hx i
  letI : Nonempty S := ⟨p.anchor⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  have lb : x i ≤ p.E x i := (p.E_const (x i) i).symm.trans_le
    (p.mono (fun j => hi j (Finset.mem_univ _)) i)
  have hn : 0 ≤ x p.anchor := by linarith [he i]
  have same : ∀ s, x s = x p.anchor := fun s =>
    p.harmonic x (fun j => by linarith [he j]) s p.anchor
  have e : p.E x i = x p.anchor := by
    exact (congrArg (fun f => p.E f i) (funext same)).trans (p.E_const (x p.anchor) i)
  have zero : x p.anchor = 0 := by linarith [he i,same i]
  exact funext fun s => (same s).trans zero

def inverse : (S → ℝ) ≃ₗ[ℝ] (S → ℝ) :=
  (LinearEquiv.ofBijective p.A ⟨p.inject,LinearMap.injective_iff_surjective.mp p.inject⟩).symm

def avg : (S → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj p.anchor).comp p.inverse.toLinearMap

theorem poisson (x : S → ℝ) (s : S) :
    p.inverse x s - p.E (p.inverse x) s + p.avg x = x s := by
  let e := LinearEquiv.ofBijective p.A ⟨p.inject,LinearMap.injective_iff_surjective.mp p.inject⟩
  exact congrFun (e.apply_symm_apply x) s

theorem strict {x : S → ℝ} (nn : ∀ i, 0 ≤ x i) {j : S} (pos : 0 < x j) : 0 < p.avg x := by
  by_contra! hn
  have same : ∀ s, p.inverse x s = p.inverse x j :=
    by
      have h (i : S) : (-p.inverse x) i ≤ p.E (-p.inverse x) i := by
        rw [map_neg,Pi.neg_apply,Pi.neg_apply]
        linarith only [hn,nn i,p.poisson x i]
      intro s
      exact neg_injective (p.harmonic _ h s j)
  have he : p.E (p.inverse x) j = p.inverse x j :=
    (congrArg (fun f => p.E f j) (funext same)).trans (p.E_const _ _)
  linarith only [hn,pos,p.poisson x j, he]

theorem positive {x : S → ℝ} (pos : ∀ i, 0 < x i) : 0 < p.avg x :=
  p.strict (fun i => (pos i).le) (pos p.anchor)

theorem negative {x : S → ℝ} (neg : ∀ i, x i < 0) : p.avg x < 0 := by
  have h := p.positive (x := -x) fun i => neg_pos.mpr (neg i)
  rwa [map_neg,neg_pos] at h

theorem stationary (x : S → ℝ) : p.avg (p.E x) = p.avg x := by
  let y := fun i => x i - x p.anchor
  have eq : p.A y = x - p.E x := by
    ext s
    change y s - p.E y s + y p.anchor = x s - p.E x s
    have he : p.E y s = p.E x s - x p.anchor := by
      change p.E (x - fun _ => x p.anchor) s = _
      rw [map_sub,Pi.sub_apply,p.E_const]
    rw [he]
    unfold y
    ring
  have e : p.avg (p.A y) = 0 := by
    let f := LinearEquiv.ofBijective p.A ⟨p.inject,LinearMap.injective_iff_surjective.mp p.inject⟩
    have h : p.inverse (p.A y) = y := f.symm_apply_apply y
    change p.inverse (p.A y) p.anchor = 0
    rw [h]
    exact sub_self _
  rw [eq,map_sub] at e
  exact (sub_eq_zero.mp e).symm

theorem avg_const (c : ℝ) : p.avg (fun _ => c) = c := by
  let z := fun _ : S => c
  have h : p.A z = z := by
    ext s
    change c - p.E z s + c = c
    rw [p.E_const,sub_self,zero_add]
  let f := LinearEquiv.ofBijective p.A ⟨p.inject,LinearMap.injective_iff_surjective.mp p.inject⟩
  have eq : p.inverse (p.A z) = z := f.symm_apply_apply z
  rw [h] at eq
  exact congrFun eq p.anchor

def shift (B : ℝ) (x : S → ℝ) : S → ℝ :=
  p.inverse x + fun _ => B + ∑ t, |p.inverse x t|

lemma shift_ge (B : ℝ) (x : S → ℝ) (s : S) : B ≤ p.shift B x s := by
  have h : |p.inverse x s| ≤ ∑ t, |p.inverse x t| :=
    Finset.single_le_sum (f := fun t => |p.inverse x t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
  rw [shift, Pi.add_apply]
  linarith [neg_le_abs (p.inverse x s)]

lemma shift_lt (B : ℝ) (x : S → ℝ) (h : 0 < p.avg x) (s : S) :
    p.shift B x s < x s + p.E (p.shift B x) s := by
  rw [shift,map_add,Pi.add_apply,Pi.add_apply,p.E_const]
  linarith only [h,p.poisson x s]

lemma shift_cont (B : ℝ) : Continuous (p.shift B) := by
  have ci : Continuous p.inverse := p.inverse.toLinearMap.continuous_of_finiteDimensional
  exact ci.add (continuous_pi fun _ => continuous_const.add (continuous_finset_sum _ fun t _ =>
    ((continuous_apply t).comp ci).abs))

lemma compare (q : Kernel S) (hp : q.P = p.P) (x v w : S → ℝ)
    (hv : ∀ s, v s = x s + q.Q s v) (hw : ∀ s, w s ≤ x s + q.β * p.E w s) :
    ∀ s, w s ≤ v s := by
  intro s
  apply sub_nonneg.mp
  apply q.nonnegative (v := fun i => v i - w i) _ s
  intro i
  change _ ≤ v i - w i
  have he : q.Q i w = q.β * p.E w i := by rw [Kernel.Q,hp]; rfl
  rw [q.sub,he,hv i]
  linarith [hw i]

/-- Uniform divergence of constant-ratio values on any compact set of
strictly positive stationary-average flows. -/
theorem large {D : Set ℝ} (compact : IsCompact D) (g : S → ℝ → ℝ)
    (cg : ∀ s, Continuous (g s)) (h : ∀ k ∈ D, 0 < p.avg (fun s => g s k)) (B : ℝ) :
    ∀ᶠ β : ℝ in 𝓝 1, ∀ q : Kernel S, q.β = β → q.P = p.P →
      ∀ k ∈ D, ∀ v : S → ℝ, (∀ s, v s = g s k + q.Q s v) → ∀ s, B ≤ v s := by
  let w := fun k => p.shift B (fun s => g s k)
  have cw : Continuous w := (p.shift_cont B).comp (continuous_pi cg)
  have ce : Continuous (fun k => p.E (w k)) := p.E.continuous_of_finiteDimensional.comp cw
  have hh : ∀ᶠ β : ℝ in 𝓝 1, ∀ k ∈ D, ∀ s, w k s < g s k + β * p.E (w k) s := by
    apply compact.eventually_forall_of_forall_eventually
    intro k hk
    apply eventually_all.mpr
    intro s
    have lc : Continuous (fun z : ℝ × ℝ => w z.2 s) := ((continuous_apply s).comp cw).comp continuous_snd
    have rc : Continuous (fun z : ℝ × ℝ => g s z.2 + z.1 * p.E (w z.2) s) :=
      ((cg s).comp continuous_snd).add (continuous_fst.mul
        (((continuous_apply s).comp ce).comp continuous_snd))
    exact (isOpen_lt lc rc).eventually_mem (show w k s < g s k + 1 * p.E (w k) s by
      rw [one_mul]; exact p.shift_lt B _ (h k hk) s)
  filter_upwards [hh] with β hβ q eq hp k hk v hv s
  exact (p.shift_ge B _ s).trans (p.compare q hp (fun i => g i k) v (w k) hv
    (fun i => by rw [eq]; exact (hβ k hk i).le) s)

/-- If one state has large continuation value regardless of the incoming
ratio, the remaining states can absorb any fixed negative flow bound.
The scale is chosen before the discount factor and the selected state. -/
theorem barriers (c : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ β : ℝ in 𝓝 1, ∀ j : S, ∃ w : S → ℝ,
      (∀ s, 0 ≤ w s) ∧ w j ≤ B ∧ ∀ s, s ≠ j → w s ≤ c + β * p.E w s := by
  let e := fun (j i : S) => if i = j then (1 : ℝ) else 0
  let x := fun j => (fun _ : S => c) + ((|c| + 1) / p.avg (e j)) • e j
  have hx (j : S) : 0 < p.avg (x j) := by
    have h : 0 < p.avg (e j) :=
      p.strict (fun i => by unfold e; split <;> norm_num) (j := j) (by simp [e])
    unfold x
    rw [map_add,p.avg_const,map_smul,smul_eq_mul,div_mul_cancel₀ _ h.ne']
    linarith [neg_le_abs c]
  let w := fun j => p.shift 0 (x j)
  have pw : ∀ j s, 0 ≤ w j s := fun j s => p.shift_ge _ _ _
  refine ⟨∑ j, w j j,Finset.sum_nonneg (fun j _ => pw j j),eventually_all.mpr ?_⟩
  intro j
  have hh : ∀ᶠ β : ℝ in 𝓝 1, ∀ s, w j s < x j s + β * p.E (w j) s := by
    apply eventually_all.mpr
    intro s
    have cr : Continuous (fun β : ℝ => x j s + β * p.E (w j) s) := by fun_prop
    exact (isOpen_lt continuous_const cr).eventually_mem (show w j s < x j s + 1 * p.E (w j) s by
      rw [one_mul]; exact p.shift_lt _ _ (hx j) s)
  filter_upwards [hh] with β hβ
  refine ⟨w j,pw j,Finset.single_le_sum (f := fun i => w i i) (fun i _ => pw i i) (Finset.mem_univ j),?_⟩
  intro i hi
  simpa [x,e,hi] using (hβ i).le

theorem propagate (q : Kernel S) (hp : q.P = p.P) (L V : S → ℝ → ℝ)
    (D : Set ℝ) (maps : ∀ s, MapsTo (L s) D D)
    (reach : ∃ F : Finset ℝ, ∀ s k, L s k = k ∨ L s k ∈ F)
    {c B : ℝ} (flow : ∀ s, ∀ k ∈ D, c + q.Q s (fun t => V t (L s k)) ≤ V s k)
    (j : S) (high : ∀ k ∈ D, B ≤ V j k)
    (bar : ∃ w : S → ℝ, (∀ s, 0 ≤ w s) ∧ w j ≤ B ∧
      ∀ s, s ≠ j → w s ≤ c + q.β * p.E w s) : ∀ s, ∀ k ∈ D, 0 ≤ V s k := by
  obtain ⟨w,pw,wj,hw⟩ := bar
  have h : ∀ s, ∀ k ∈ D, 0 ≤ V s k - w s := by
    apply (q.kill (Finset.univ.erase j)).compare_zero L (fun s k => V s k - w s) D maps reach
    intro s k hk
    by_cases hs : s = j
    · subst s
      simpa [Kernel.Q,Kernel.kill] using (sub_nonneg.mpr (wj.trans (high k hk)))
    have he : (q.kill (Finset.univ.erase j)).Q s (fun t => V t (L s k) - w t) =
        q.Q s (fun t => V t (L s k)) - q.β * p.E w s := by
      have e : q.Q s w = q.β * p.E w s := by rw [Kernel.Q,hp]; rfl
      rw [← e,← q.sub]
      simp [Kernel.kill,Kernel.Q,hs]
    change _ ≤ V s k - w s
    rw [he]
    linarith [flow s k hk,hw s hs]
  exact fun s k hk => (pw s).trans (sub_nonneg.mp (h s k hk))

end Chain
end MarkovEquilibrium.Revision.Patient
