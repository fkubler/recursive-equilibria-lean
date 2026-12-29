import MarkovEquilibrium.Revision.Patience

/-! The quantitative estimate (104), Appendix C.1. Hitting times are
expressed by the finite first-step equations. We construct them with the
Poisson inverse, then use them as comparison functions for the discounted
recursion. The proof also identifies the invariant probability vector. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Patient.Chain
open Classical Set Sweep
variable {S : Type*} [Fintype S] (p : Chain S)

def unitFlow (j i : S) : ℝ := if i = j then 1 else 0

def π (j : S) := p.avg (unitFlow j)

theorem π_pos (j : S) : 0 < p.π j :=
  p.strict (fun i => by simp [unitFlow]; split <;> norm_num) (j := j) (by simp [unitFlow])

theorem avg_repr (x : S → ℝ) : p.avg x = ∑ j, p.π j * x j := by
  have h : x = ∑ j, x j • unitFlow j := by
    ext i
    simp [unitFlow,Finset.sum_apply]
  calc
    p.avg x = p.avg (∑ j, x j • unitFlow j) := congrArg p.avg h
    _ = _ := by
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl)

theorem invariant : (∀ i, 0 < p.π i) ∧ (∑ i, p.π i) = 1 ∧
    ∀ j, ∑ i, p.π i * p.P i j = p.π j := by
  refine ⟨p.π_pos,?_,?_⟩
  · simpa using (p.avg_repr (fun _ => 1)).symm.trans (p.avg_const 1)
  intro j
  have h : p.E (unitFlow j) = fun i => p.P i j := by
    ext i
    change ∑ t, p.P i t * unitFlow j t = p.P i j
    simp [unitFlow]
  rw [← p.avg_repr (fun i => p.P i j),← h,p.stationary]
  rfl

theorem avg_mono {x y : S → ℝ} (h : ∀ s, x s ≤ y s) : p.avg x ≤ p.avg y := by
  rw [p.avg_repr,p.avg_repr]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (p.π_pos j).le)

def hitting (j : S) : S → ℝ :=
  let x := (fun _ : S => (1 : ℝ)) - (p.π j)⁻¹ • unitFlow j
  p.inverse x - fun _ => p.inverse x j

theorem hitting_target (j : S) : p.hitting j j = 0 := sub_self _

theorem first_step (j i : S) (ne : i ≠ j) :
    p.hitting j i = 1 + p.E (p.hitting j) i := by
  let x := (fun _ : S => (1 : ℝ)) - (p.π j)⁻¹ • unitFlow j
  have a : p.avg x = 0 := by
    unfold x
    rw [map_sub,map_smul,p.avg_const,smul_eq_mul]
    change 1 - (p.π j)⁻¹ * p.π j = 0
    rw [inv_mul_cancel₀ (p.π_pos j).ne',sub_self]
  have e : x i = 1 := by simp [x,unitFlow,ne]
  change p.inverse x i - p.inverse x j = 1 + p.E (p.inverse x - fun _ => p.inverse x j) i
  rw [map_sub p.E,Pi.sub_apply,p.E_const]
  linarith only [p.poisson x i,e,a]

theorem hitting_unique (j : S) (h : S → ℝ) (hj : h j = 0)
    (eq : ∀ i, i ≠ j → h i = 1 + p.E h i) : h = p.hitting j := by
  let f := h - p.hitting j
  have e (i : S) (ne : i ≠ j) : f i = p.E f i := by
    unfold f
    rw [map_sub,Pi.sub_apply,Pi.sub_apply,eq i ne,p.first_step j i ne]
    ring
  have step : f = p.E f := by
    have key : p.avg (f - p.E f) = 0 := by rw [map_sub,p.stationary,sub_self]
    rw [p.avg_repr,Finset.sum_eq_single j] at key
    · ext i
      by_cases ne : i = j
      · subst i; exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (p.π_pos _).ne')
      exact e i ne
    · intro i _ ne
      simp [e i ne]
    · simp
  have same (i : S) := p.harmonic f (fun i => (congrFun step i).le) i j
  ext i
  apply sub_eq_zero.mp
  exact (same i).trans (by simp [f,hj,p.hitting_target])

theorem hitting_nn (j i : S) : 0 ≤ p.hitting j i := by
  letI : Nonempty S := ⟨j⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ (p.hitting j) Finset.univ_nonempty
  apply le_trans _ (hk i (Finset.mem_univ _))
  by_cases e : k = j
  · rw [e,p.hitting_target]
  have lo := (p.E_const (p.hitting j k) k).symm.trans_le
    (p.mono (fun s => hk s (Finset.mem_univ _)) k)
  linarith only [lo,p.first_step j k e]

def maxTime : ℝ :=
  letI : Nonempty S := ⟨p.anchor⟩
  Finset.univ.sup' Finset.univ_nonempty (fun z : S × S => p.hitting z.2 z.1)

theorem hitting_le (j i : S) : p.hitting j i ≤ p.maxTime :=
  Finset.le_sup' (fun z : S × S => p.hitting z.2 z.1) (Finset.mem_univ (i,j))

theorem maxTime_nn : 0 ≤ p.maxTime :=
  (p.hitting_nn p.anchor p.anchor).trans (p.hitting_le _ _)

variable (q : Kernel S) {M δ : ℝ} {x v : S → ℝ}

lemma hit_subsolution (m : 0 ≤ M) (j i : S) (ne : i ≠ j) {B : ℝ}
    (hi : (1-q.β)*B ≤ M) :
    B - 2*M*p.hitting j i ≤
      -M + q.β * p.E (fun t => B - 2*M*p.hitting j t) i := by
  have e : p.E (fun t => B - 2*M*p.hitting j t) i = B - 2*M*p.E (p.hitting j) i := by
    change p.E ((fun _ => B) - (2*M) • p.hitting j) i = _
    rw [map_sub p.E,map_smul p.E,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,p.E_const]
  have nonneg : 0 ≤ p.E (p.hitting j) i :=
    (p.E_const 0 i).symm.trans_le (p.mono (p.hitting_nn j) i)
  rw [e,p.first_step _ _ ne]
  linarith only [hi,mul_nonneg (mul_nonneg (sub_pos.mpr q.lt).le m) nonneg]

lemma spread (hp : q.P = p.P) (m : 0 ≤ M) (bound : ∀ i, |x i| ≤ M)
    (hv : ∀ i, v i = x i + q.Q i v) (i j : S) :
    v j - 2*M*p.hitting j i ≤ v i := by
  letI : Nonempty S := ⟨i⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hi : (1-q.β)*v j ≤ M := by
    rcases le_total (v k) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr q.lt).le
        ((hk j (Finset.mem_univ _)).trans h)).trans m
    refine (mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ _)) (sub_pos.mpr q.lt).le).trans ?_
    linarith only [hv k,(abs_le.mp (bound k)).2,
      q.upper k h (fun s => hk s (Finset.mem_univ _))]
  let w := fun t => v j - 2*M*p.hitting j t
  apply sub_nonneg.mp
  apply (q.kill (Finset.univ.erase j)).nonnegative (v := fun t => v t - w t) _ i
  intro s
  by_cases ne : s = j
  · subst s; simp [Kernel.Q,Kernel.kill,w,p.hitting_target]
  have e : (q.kill (Finset.univ.erase j)).Q s (fun t => v t - w t) =
      q.Q s v - q.β * p.E w s := by
    have e : q.Q s w = q.β * p.E w s := by rw [Kernel.Q,hp]; rfl
    rw [← e,← q.sub]
    simp [Kernel.Q,Kernel.kill,ne]
  rw [e]
  have lo : w s ≤ -M + q.β * p.E w s := p.hit_subsolution q m _ _ ne hi
  change _ ≤ v s - w s
  linarith only [lo,hv s,(abs_le.mp (bound s)).1]

/-- Equation (104) for a state vector of flows bounded by M, with
stationary average at least δ. The two household bounds are instances
at any fixed ratio in their respective compact intervals. -/
theorem eq104 (hp : q.P = p.P) (m : 0 ≤ M) (bound : ∀ i, |x i| ≤ M)
    (hv : ∀ i, v i = x i + q.Q i v) (mean : δ ≤ p.avg x) (i : S) :
    δ/(1-q.β) - 2*M*p.maxTime ≤ v i := by
  have eq : v = x + q.β • p.E v := by
    ext s
    rw [hv s,Kernel.Q,hp]
    rfl
  have ev : p.avg v = p.avg x + q.β * p.avg v := by
    have hh := congrArg p.avg eq
    rwa [map_add,map_smul,smul_eq_mul,p.stationary] at hh
  have lower : δ/(1-q.β) ≤ p.avg v := (div_le_iff₀ (sub_pos.mpr q.lt)).mpr
    (by linarith only [mean,ev])
  have upper : p.avg v ≤ p.avg (fun _ => v i + 2*M*p.maxTime) := by
    apply p.avg_mono
    intro j
    linarith only [p.spread q hp m bound hv i j,
      mul_le_mul_of_nonneg_left (p.hitting_le j i) m]
  rw [p.avg_const] at upper
  linarith only [lower,upper]

theorem explicit_barrier (m : 0 ≤ M) (small : 4*(1-q.β)*M*p.maxTime ≤ δ)
    (δM : δ ≤ M) : p.Barrier q (-M) (2*M*p.maxTime) := by
  intro j
  refine ⟨fun s => 2*M*p.maxTime - 2*M*p.hitting j s,?_,?_,?_⟩
  · intro s
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (p.hitting_le _ _) (by positivity))
  · simp [p.hitting_target]
  · intro i ne
    refine p.hit_subsolution q m j i ne ?_
    linarith only [small,δM,m]

end MarkovEquilibrium.Revision.Patient.Chain

namespace MarkovEquilibrium.Revision.Patient.Chain
open Set Sweep
variable {S : Type*} [Fintype S] (p : Chain S)

theorem quantitative (d : TwoSharing.Economy S)
    (row : ∀ s, ∑ t, d.P s t = 1) (hp : d.P = p.P)
    {u m v M δ : ℝ} (um : u ≤ m) (mv : m ≤ v) (nn : 0 ≤ M)
    (hu : p.mean d.g₁ u = 0) (hv : p.mean d.g₂ v = 0)
    (c₁ : ∀ s k, m ≤ k → |d.g₁ s k| ≤ M) (c₂ : ∀ s k, k ≤ m → |d.g₂ s k| ≤ M)
    (h₁ : ∀ k ∈ Icc m v, δ ≤ p.mean d.g₁ k)
    (h₂ : ∀ k ∈ Icc u m, δ ≤ p.mean d.g₂ k)
    (small : 4*(1-d.β)*M*p.maxTime ≤ δ) : HasCommon d := by
  let q := kernel d row
  have δM : δ ≤ M := (h₁ _ ⟨le_rfl,mv⟩).trans ((p.avg_mono
    (fun s => (abs_le.mp (c₁ s m le_rfl)).2)).trans_eq (p.avg_const M))
  have hi : 2*M*p.maxTime ≤ δ/(1-q.β) - 2*M*p.maxTime := by
    rw [le_sub_iff_add_le,le_div_iff₀ (sub_pos.mpr q.lt)]
    change _*(1-d.β) ≤ δ
    linarith only [small]
  refine assemble p d row hp um mv (mul_nonneg (show 0 ≤ 2*M by positivity) p.maxTime_nn) hu hv
    (fun s k h => (abs_le.mp (c₁ s k h)).1)
    (fun s k h => (abs_le.mp (c₂ s k h)).1)
    (p.explicit_barrier q nn small δM) ?_ ?_
  · intro k hk x hx s
    exact hi.trans (p.eq104 q hp nn (fun t => c₁ t k hk.1) hx (h₁ k hk) s)
  · intro k hk x hx s
    exact hi.trans (p.eq104 q hp nn (fun t => c₂ t k hk.2) hx (h₂ k hk) s)

end MarkovEquilibrium.Revision.Patient.Chain
