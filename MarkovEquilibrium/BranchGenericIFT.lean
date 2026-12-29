import MarkovEquilibrium.BranchGeneral

/-! # The implicit-function step with a block-triangular derivative -/

noncomputable section
namespace MarkovEquilibrium.Branch.Generic
open Model FinitePrimitives Filter Topology

theorem implicit_price (G : Triple × Triple → Triple) (w : Triple)
    (hs : ContDiffAt ℝ 1 G (1,w)) (hz : G (1,w) = 0)
    (hr : jacDet (fun v => G (1,v)) w ≠ 0) :
    ∃ f : Triple → Triple, ContDiffAt ℝ 1 f 1 ∧ f 1 = w ∧
      ∀ᶠ z in 𝓝 ((1:Triple),w), G z = 0 → z.2 = f z.1 := by
  let T : Triple × Triple → Triple × Triple := fun z => (z.1,G z)
  have ht : ContDiffAt ℝ 1 T (1,w) := contDiffAt_fst.prodMk hs
  let A := fderiv ℝ G (1,w)
  have hd : HasFDerivAt G A (1,w) := (hs.differentiableAt le_rfl).hasFDerivAt
  let L := (ContinuousLinearMap.fst ℝ Triple Triple).prod A
  have hl : HasFDerivAt T L (1,w) := hasFDerivAt_fst.prodMk hd
  have hd' := hd.comp (f := fun v => ((1:Triple),v)) w
    ((hasFDerivAt_const (𝕜 := ℝ) (1:Triple) w).prodMk (hasFDerivAt_id w))
  have hA : Function.Injective (fun v : Triple => A (0,v)) := by
    let E := LinearMap.equivOfDetNeZero (fderiv ℝ (fun v => G (1,v)) w).toLinearMap hr
    intro u v huv
    apply E.injective
    change fderiv ℝ (fun v => G (1,v)) w u = fderiv ℝ (fun v => G (1,v)) w v
    rw [show fderiv ℝ (fun v => G (1,v)) w = _ from hd'.fderiv]
    exact huv
  have hL : Function.Injective L.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨u,v⟩ h
    have h' : (u,A (u,v)) = (0,0) := LinearMap.mem_ker.mp h
    have hu := (Prod.mk.inj h').1
    subst u
    have hv : v = 0 := hA (by simpa using (Prod.mk.inj h').2)
    subst v
    exact Submodule.zero_mem _
  let E := (LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv
  have he : HasFDerivAt T (E : (Triple × Triple) →L[ℝ] (Triple × Triple)) (1,w) := hl
  let inv := ht.localInverse he le_rfl
  have hinv : ContDiffAt ℝ 1 inv (T (1,w)) := ht.to_localInverse he le_rfl
  have heq : T (1,w) = (1,0) := Prod.ext rfl hz
  rw [heq] at hinv
  have hstrict : HasStrictFDerivAt T (E : (Triple × Triple) →L[ℝ] (Triple × Triple)) (1,w) :=
    ht.hasStrictFDerivAt' he le_rfl
  refine ⟨fun x => (inv (x,0)).2,?_,?_,?_⟩
  · exact (hinv.comp (f := fun x => (x,0)) _ (contDiffAt_id.prodMk contDiffAt_const)).snd
  · change (inv (1,0)).2 = w
    rw [← heq]
    exact congrArg Prod.snd hstrict.localInverse_apply_image
  · filter_upwards [hstrict.eventually_left_inverse] with z h
    intro hg
    have he : inv (z.1,G z) = z := h
    rw [hg] at he
    exact congrArg Prod.snd he.symm

end MarkovEquilibrium.Branch.Generic
