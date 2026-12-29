import MarkovEquilibrium.Revision.SharpSelection
import MarkovEquilibrium.Revision.SharpMarket

/-! Appendix B.4, Step 10. Introduce excess supplies C as independent
parameters. Eliminating the two price levels gives a single equation for
the relative price root y. Its derivative in y is nonzero at ε=0, C=0. -/
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots.Setup
open Model Branch FinitePrimitives Filter Topology Real Set
attribute [local simp] Matrix.cons_val_two
set_option maxHeartbeats 2100000
variable {γ ι : ℝ} (q : Setup γ ι)


abbrev Param := ℝ × Triple

/-- Implicit function for a scalar equation with parameters.
We retain local uniqueness for every nearby parameter and root. -/
lemma implicit_scalar (G : Param × ℝ → ℝ) (w a : ℝ)
    (hs : ContDiffAt ℝ 1 G (0,w)) (hz : G (0,w) = 0)
    (hd₀ : HasDerivAt (fun v => G (0,v)) a w) (ha : a ≠ 0) :
    ∃ f : Param → ℝ, ContDiffAt ℝ 1 f 0 ∧ f 0 = w ∧
      ∀ᶠ z in 𝓝 ((0:Param),w), G z = 0 → z.2 = f z.1 := by
  let T : Param × ℝ → Param × ℝ := fun z => (z.1,G z)
  have ht : ContDiffAt ℝ 1 T (0,w) := contDiffAt_fst.prodMk hs
  let A := fderiv ℝ G (0,w)
  have hd : HasFDerivAt G A (0,w) := (hs.differentiableAt le_rfl).hasFDerivAt
  let L := (ContinuousLinearMap.fst ℝ Param ℝ).prod A
  have hl : HasFDerivAt T L (0,w) := hasFDerivAt_fst.prodMk hd
  have hd' := hd.comp (f := fun v => ((0:Param),v)) w
    ((hasFDerivAt_const (𝕜 := ℝ) (0:Param) w).prodMk (hasFDerivAt_id w))
  have hL : Function.Injective L.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨u,v⟩ h
    have h' : (u,A (u,v)) = (0,0) := LinearMap.mem_ker.mp h
    have hu := (Prod.mk.inj h').1
    subst u
    have hv : A (0,v) = v * a := DFunLike.congr_fun (hd'.unique hd₀.hasFDerivAt) v
    have hv' : v = 0 := (mul_eq_zero.mp (hv.symm.trans (Prod.mk.inj h').2)).resolve_right ha
    subst v
    exact Submodule.zero_mem _
  let E := (LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv
  have he : HasFDerivAt T (E : (Param × ℝ) →L[ℝ] (Param × ℝ)) (0,w) := hl
  let inv := ht.localInverse he le_rfl
  have hinv : ContDiffAt ℝ 1 inv (T (0,w)) := ht.to_localInverse he le_rfl
  have heq : T (0,w) = (0,0) := Prod.ext rfl hz
  rw [heq] at hinv
  have hstrict : HasStrictFDerivAt T (E : (Param × ℝ) →L[ℝ] (Param × ℝ)) (0,w) :=
    ht.hasStrictFDerivAt' he le_rfl
  refine ⟨fun x => (inv (x,0)).2,?_,?_,?_⟩
  · exact (hinv.comp (f := fun x => (x,0)) _ (contDiffAt_id.prodMk contDiffAt_const)).snd
  · change (inv (0,0)).2 = w
    rw [← heq]
    exact congrArg Prod.snd hstrict.localInverse_apply_image
  · filter_upwards [hstrict.eventually_left_inverse] with z h
    intro hg
    have he : inv (z.1,G z) = z := h
    rw [hg] at he
    exact congrArg Prod.snd he.symm

lemma det_of_local_recovery (F L : Triple → Triple) (w : Triple)
    (hf : DifferentiableAt ℝ F w) (hz : F w = 0) (hl : DifferentiableAt ℝ L 0)
    (he : ∀ᶠ u in 𝓝 w, L (F u) = u) : jacDet F w ≠ 0 := by
  have hh : DifferentiableAt ℝ L (F w) := hz.symm ▸ hl
  have heq := (hh.hasFDerivAt.comp w hf.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℝ) w).congr_of_eventuallyEq he)
  intro h
  apply not_le_of_gt (LinearMap.bot_lt_ker_of_det_eq_zero h)
  intro v hv
  have h₀ : fderiv ℝ F w v = 0 := LinearMap.mem_ker.mp hv
  have h₁ : fderiv ℝ L (F w) (fderiv ℝ F w v) = v := DFunLike.congr_fun heq v
  rw [h₀,map_zero] at h₁
  exact h₁.symm

/-- The two clearing equations after elimination of the tail price.
The arguments are ((ε,C), y) with C the vector of excess supplies. -/
def G (z : Param × ℝ) : ℝ :=
  let y := z.2
  let ε := z.1.1
  let C := z.1.2
  (1+q.d+2*ε-C 1)*(y+y^γ) - (y^γ+ε) -
    (ε+q.K)*((1+(2*ε-C 2)*q.t)*(1+y^(γ-1))-q.t*(y^γ+ε))

lemma G_zero (y : ℝ) : q.G (0,y) = residual γ q.d q.t q.K y := by
  simp only [G,residual,Prod.fst_zero,Prod.snd_zero,Pi.zero_apply]
  ring

lemma G_smooth {y : ℝ} (h : 0 < y) : ContDiffAt ℝ 1 q.G (0,y) := by
  have hp (r : ℝ) : ContDiffAt ℝ 1 (fun z : Param × ℝ => z.2^r) (0,y) :=
    contDiffAt_snd.rpow_const_of_ne h.ne'
  unfold G
  dsimp only
  fun_prop (disch := first | exact h.ne' | simp [h.ne'])

lemma solver (s : Selection q) (i : Bool) :
    ∃ k : Param → ℝ, k 0 = s.y i ∧
      ∀ᶠ z in 𝓝 ((0:Param),s.y i),
        ContDiffAt ℝ 1 k z.1 ∧ (q.G z = 0 → z.2 = k z.1) := by
  have he : (fun v => q.G (0,v)) = residual γ q.d q.t q.K := funext q.G_zero
  obtain ⟨k,hk,h0,hz⟩ := implicit_scalar q.G _ _ (q.G_smooth (s.pos i))
    ((q.G_zero _).trans (s.root i)) (by rw [he]; exact derivative _ _ _ _ (s.pos i))
    (s.simple i)
  exact ⟨k,h0,((continuous_fst.continuousAt (x := ((0:Param),s.y i))).eventually
    (hk.eventually (by simp))).and hz⟩

end MarkovEquilibrium.Revision.ThreeRoots.Setup
