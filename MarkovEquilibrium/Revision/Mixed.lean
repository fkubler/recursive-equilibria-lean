import MarkovEquilibrium.Revision.MixedSupport
import MarkovEquilibrium.Revision.MixedInterval
import MarkovEquilibrium.Revision.Common

/-!
# Proposition 2

The same rational economy and tree witness the two equilibrium claims.
For part (b) we use precisely the current-ratio conditions of Appendix C.1.
The coordinate transformation is made explicit, including the identity
of the sharing rule with the general function defined by TwoSharing.
-/
noncomputable section
namespace MarkovEquilibrium.Revision.Mixed
open Model TwoAcyclic Real Set
open TwoPath (econ)
set_option maxHeartbeats 1500000

def key (x : ℝ) := 3 * log x
def rootRatio (k : ℝ) := exp (k/3)

lemma rr_mono : StrictMono rootRatio :=
  fun _ _ h => exp_lt_exp.mpr (div_lt_div_of_pos_right h (by norm_num))
lemma rr_pos (k : ℝ) : 0 < rootRatio k := exp_pos _
lemma rr_key {x : ℝ} (hx : 0 < x) : rootRatio (key x) = x := by
  rw [rootRatio,key,mul_div_cancel_left₀ _ (by norm_num),exp_log hx]
lemma key_rr (k : ℝ) : key (rootRatio k) = k := by
  rw [rootRatio,key,log_exp,mul_div_cancel₀ _ (by norm_num)]
lemma key_mono {x y : ℝ} (hx : 0 < x) (h : x < y) : key x < key y :=
  mul_lt_mul_of_pos_left (log_lt_log hx h) (by norm_num)

lemma clearing (s : Shock) {x : ℝ} (hx : 0 < x) :
    (econ E).E s - C s x false = C s x true := by
  change E.resources s - _ = _
  rw [resources]
  have h := C_sum s hx
  rw [Fintype.sum_bool] at h
  linarith

lemma sharing (s : Shock) {x : ℝ} (hx : 0 < x) :
    (econ E).c₁ s (key x) = C s x false ∧ (econ E).c₂ s (key x) = C s x true := by
  have h := C_pos s hx true
  have k := C_pos s hx false
  have hu := u_pos s
  have m : (econ E).κ s (C s x false) = key x := by
    unfold TwoSharing.Economy.κ
    rw [clearing s hx]
    change 3 * log (C s x false) - 3 * log (C s x true) -
      log (κ s * u s ^ 3 / κ s) = 3 * log x
    have he : C s x false / C s x true = u s * x := by
      simp only [C,Bool.false_eq_true,if_false,if_true]
      field_simp
    rw [← mul_sub,← log_div k.ne' h.ne',he,mul_div_cancel_left₀ _ (κ_pos s).ne',
      log_pow,log_mul hu.ne' hx.ne']
    norm_num
    ring
  have e₁ : (econ E).c₁ s (key x) = C s x false := by
    rw [← m]
    exact (econ E).c_κ s ⟨k,sub_pos.mp ((clearing s hx).symm ▸ h)⟩
  refine ⟨e₁,?_⟩
  rw [TwoSharing.Economy.c₂,e₁,clearing s hx]

lemma flows (s : Shock) {x : ℝ} (hx : 0 < x) :
    (econ E).g₁ s (key x) = A s x / x^3 ∧ (econ E).g₂ s (key x) = B s x := by
  obtain ⟨h₁,h₂⟩ := sharing s hx
  unfold TwoSharing.Economy.g₁ TwoSharing.Economy.g₂ TwoSharing.Economy.m₁ TwoSharing.Economy.m₂
  rw [h₁,h₂,A_eq s hx,B_eq s hx]
  constructor
  · change E.taste false s * (C s x false)^(-E.gamma false) * (C s x false - e s false) = _
    rw [static s hx]
    simp only [Bool.false_eq_true,if_false]
    ring
  · change E.taste true s * (C s x true)^(-E.gamma true) * (C s x true - e s true) = _
    rw [static s hx,if_pos rfl,div_one]

/-- The hypotheses on the interval policy in Lemma 10, with Z defined
on current ratios. Boundedness is unnecessary for this impossibility. -/
def HasIntervals (M : Economy Bool Shock) : Prop :=
  ∃ (l r : Shock → ℝ) (Z₁ Z₂ : Shock → ℝ → ℝ), (∀ s, l s ≤ r s) ∧
    (∀ s, ∀ k ∈ Icc (l s) (r s), 0 ≤ Z₁ s k ∧ 0 ≤ Z₂ s k) ∧
    (∀ s, ∀ k ∈ Icc (l s) (r s),
      Z₁ s k = (econ M).g₁ s k + M.beta * ∑ t, M.transition s t * Z₁ t (Sweep.L l r t k) ∧
      Z₂ s k = (econ M).g₂ s k + M.beta * ∑ t, M.transition s t * Z₂ t (Sweep.L l r t k)) ∧
    (∀ s k, (k < Sweep.L l r s k → Z₁ s (Sweep.L l r s k) = 0) ∧
      (Sweep.L l r s k < k → Z₂ s (Sweep.L l r s k) = 0))

/-- Proposition 2(b). No single interval per shock solves the
equations at every inherited log ratio for this same economy. -/
theorem proposition2b : ¬ HasIntervals E := by
  rintro ⟨l,r,Z₁,Z₂,lr,nz,eq,comp⟩
  let p : Interval := ⟨fun s => rootRatio (l s), fun s => rootRatio (r s),
    fun _ => rr_pos _, fun s => rr_mono.monotone (lr s),
    fun s x => Z₁ s (key x), fun s x => Z₂ s (key x)⟩
  have convert (s : Shock) {x : ℝ} (hx : 0 < x) :
      key (p.adjust s x) = Sweep.L l r s (key x) := by
    have e : rootRatio (Sweep.L l r s (key x)) = p.adjust s x := by
      rw [Sweep.L,clamp,rr_mono.monotone.map_max,rr_mono.monotone.map_min,rr_key hx]
      rfl
    rw [← e,key_rr]
  have pos (s : Shock) (x : ℝ) (h : p.adjust s x = x) : 0 < x :=
    (p.positive s x).trans_eq h
  have mem (s : Shock) (x : ℝ) (h : p.adjust s x = x) : key x ∈ Icc (l s) (r s) := by
    have hin : Sweep.L l r s (key x) ∈ Icc (l s) (r s) := clamp_mem (lr s) _
    rw [← convert s (pos s x h),h] at hin
    exact hin
  apply Interval.Consistent.impossible (p := p)
  refine ⟨fun s x h => nz s _ (mem s x h),?_,?_,?_,?_⟩
  · intro s x h
    have hx := pos s x h
    have he := (eq s _ (mem s x h)).1
    simp only [(flows s hx).1,← convert _ hx] at he
    exact he
  · intro s x h
    have hx := pos s x h
    have he := (eq s _ (mem s x h)).2
    simp only [(flows s hx).2,← convert _ hx] at he
    exact he
  · intro s x hx h
    have hr := (comp s (key x)).1
    rw [← convert s hx] at hr
    exact hr (key_mono hx h)
  · intro s x hx h
    have hf := (comp s (key x)).2
    rw [← convert s hx] at hf
    exact hf (key_mono (p.positive s x) h)

/-- Proposition 2. A single three-shock economy with constant aggregate
endowment and common risk aversion three. The same initial shock and
division of the pledgeable resource work for all of the equilibria. -/
theorem proposition2 :
    Fintype.card Shock = 3 ∧
    ∃ (M : Economy Bool Shock) (U : EventTree M Node),
      (∀ i, M.gamma i = 3) ∧ (∀ s, M.resources s = 1) ∧
      U.shock U.root = Shock.a ∧ (∀ s, M.pledgeable false s = 0) ∧
      (∃ z, IsMarkov M U z ∧ (Support M U z).Finite ∧ (Support M U z).ncard = 2) ∧
      (∃ f : ℝ → AllocationPrices Bool Node, Function.Injective f ∧
        ∀ t, IsMarkov M U (f t) ∧ (Support M U (f t)).Infinite) ∧
      ¬ HasIntervals M := by
  exact ⟨by decide,E,T,fun _ => rfl,resources,rfl,fun _ => rfl,
    proposition2a.1,proposition2a.2,proposition2b⟩

end MarkovEquilibrium.Revision.Mixed
