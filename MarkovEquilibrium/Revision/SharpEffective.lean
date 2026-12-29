import MarkovEquilibrium.Revision.SharpEffSigns

/-! Appendix B.4, Steps 8 and 9. Both effective wealth monotonicities
hold on the same open interval for every sufficiently small perturbation. -/
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots
open Filter Set Topology Eff
set_option maxHeartbeats 3000000
variable {γ ι d t K θ D y : ℝ}

namespace Eff

theorem local_signs (q : Cusp γ ι) (hθ : 0 < θ) (h₁ : θ < 1) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,q.c), Signs γ (q.D p.1) (q.T p.1) q.K θ q.c p.2 := by
  have h := center q hθ h₁
  let L := 𝓝 ((0:ℝ),q.c)
  have hd : Tendsto (fun p : ℝ × ℝ => q.D p.1) L (𝓝 q.d) := by
    simpa [L] using (q.cont_D.comp continuous_fst).tendsto ((0:ℝ),q.c)
  have ht : Tendsto (fun p : ℝ × ℝ => q.T p.1) L (𝓝 q.t) := by
    simpa [L] using (q.cont_T.comp continuous_fst).tendsto ((0:ℝ),q.c)
  have hy : Tendsto (fun p : ℝ × ℝ => p.2) L (𝓝 q.c) := continuous_snd.tendsto _
  have cphi := (dφ γ q.cp).continuousAt.tendsto.comp hy
  have cpsi := (dψ γ q.cp).continuousAt.tendsto.comp hy
  have cps : ContinuousAt (ps γ) q.c := by
    have hp := q.cp
    unfold ps ph φ
    fun_prop (disch := first | positivity | exact Or.inl hp.ne')
  have cs := cps.tendsto.comp hy
  have cf := (hy.mul ((tendsto_const_nhds.add hd).sub cphi) :
    Tendsto (fun p : ℝ × ℝ => p.2*(1+q.D p.1-φ γ p.2)) L
      (𝓝 (q.c*(1+q.d-φ γ q.c)))).div_const q.K
  have cg : Tendsto (fun p : ℝ × ℝ => g γ (q.T p.1) p.2) L (𝓝 (g γ q.t q.c)) :=
    tendsto_const_nhds.sub (ht.mul cpsi)
  have df' : Tendsto (fun p : ℝ × ℝ => fp γ (q.D p.1) q.K p.2) L (𝓝 (fp γ q.d q.K q.c)) :=
    ((tendsto_const_nhds.add hd).sub cs).div_const q.K
  have dg' : Tendsto (fun p : ℝ × ℝ => gp γ (q.T p.1) p.2) L (𝓝 (gp γ q.t q.c)) :=
    ht.neg.mul cs
  have hz : Tendsto (fun p : ℝ × ℝ => z γ (q.D p.1) (q.T p.1) q.K θ p.2) L
      (𝓝 (z γ q.d q.t q.K θ q.c)) := cg.sub (cf.const_mul (1-θ))
  have dz' := dg'.sub (df'.const_mul (1-θ))
  have ca : Tendsto (fun p : ℝ × ℝ => Abar γ (q.D p.1) (q.T p.1) q.K θ q.c p.2) L
      (𝓝 (Abar γ q.d q.t q.K θ q.c q.c)) :=
    ((tendsto_const_nhds.sub cpsi).const_mul θ).add (((cg.sub cf).const_mul (1-θ)).div ht q.tp.ne')
  have da' := (cs.neg.const_mul θ).add (((dg'.sub df').const_mul (1-θ)).div ht q.tp.ne')
  have atest : Tendsto (fun p : ℝ × ℝ => aTest γ (q.D p.1) (q.T p.1) q.K θ q.c p.2) L
      (𝓝 (aTest γ q.d q.t q.K θ q.c q.c)) :=
    (cf.mul da').sub ((df'.const_mul γ).mul ca)
  have pow (r : ℝ) := hy.rpow_const (p := r) (Or.inl q.cp.ne')
  have scale := (tendsto_const_nhds (x := 1-θ)).div ht q.tp.ne'
  have cm := ((hd.mul (pow γ)).add cpsi).add (scale.mul cf)
  have dm' := ((hd.mul ((pow (γ-1)).const_mul γ)).add cs).add (scale.mul df')
  have ctest : Tendsto (fun p : ℝ × ℝ => cTest γ (q.D p.1) (q.T p.1) q.K θ p.2) L
      (𝓝 (cTest γ q.d q.t q.K θ q.c)) :=
    (hz.mul dm').sub ((dz'.const_mul γ).mul cm)
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact (hy.eventually (lt_mem_nhds a)).and ((cf.eventually (lt_mem_nhds b)).and
    ((hz.eventually (lt_mem_nhds c)).and ((ca.eventually (lt_mem_nhds d)).and
      ((atest.eventually (gt_mem_nhds e)).and (ctest.eventually (lt_mem_nhds f))))))

theorem decreasing {s : Set ℝ} (cs : Convex ℝ s) (h : ∀ y ∈ s, Signs γ d t K θ D y) :
    StrictAntiOn (Aeff γ d t K θ D) s := by
  have hd (x) (hx : x ∈ s) : HasDerivAt (Aeff γ d t K θ D)
      (((1/f γ d K x)^γ/f γ d K x) * aTest γ d t K θ D x) x :=
    quotient γ one_pos (h x hx).2.1 (df γ d K (h x hx).1) (da γ d t K θ D (h x hx).1)
  apply strictAntiOn_of_deriv_neg cs (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt)
  intro x hx
  have hm := h x (interior_subset hx)
  rw [(hd x (interior_subset hx)).deriv]
  exact mul_neg_of_pos_of_neg
    (div_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hm.2.1) _) hm.2.1) hm.2.2.2.2.1

theorem increasing {s : Set ℝ} (hθ : 0 < θ) (cs : Convex ℝ s)
    (h : ∀ y ∈ s, Signs γ d t K θ D y) : StrictMonoOn (Ceff γ d t K θ D) s := by
  have hd (x) (hx : x ∈ s) : HasDerivAt (Ceff γ d t K θ D)
      (((θ/z γ d t K θ x)^γ/z γ d t K θ x) * cTest γ d t K θ x) x :=
    quotient γ hθ (h x hx).2.2.1 (dz γ d t K θ (h x hx).1) (dm γ d t K θ (h x hx).1)
  apply strictMonoOn_of_deriv_pos cs (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt)
  intro x hx
  have hm := h x (interior_subset hx)
  rw [(hd x (interior_subset hx)).deriv]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos (div_pos hθ hm.2.2.1) _) hm.2.2.1) hm.2.2.2.2.2

end Eff

theorem Cusp.effective (q : Cusp γ ι) (hθ : 0 < θ) (h₁ : θ < 1) :
    ∃ l u, 0 < l ∧ l < q.c ∧ q.c < u ∧ ∀ᶠ e in 𝓝 (0:ℝ),
      (∀ y ∈ Ioo l u, 0 < Abar γ (q.D e) (q.T e) q.K θ q.c y) ∧
      StrictAntiOn (Aeff γ (q.D e) (q.T e) q.K θ q.c) (Ioo l u) ∧
      StrictMonoOn (Ceff γ (q.D e) (q.T e) q.K θ q.c) (Ioo l u) := by
  obtain ⟨s,hs,t,ht,h⟩ := mem_nhds_prod_iff.mp (local_signs q hθ h₁)
  obtain ⟨l,u,hc,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  obtain ⟨w,hw,wc⟩ := exists_between (max_lt hc.1 q.cp)
  refine ⟨w,u,(le_max_right _ _).trans_lt hw,wc,hc.2,?_⟩
  filter_upwards [hs] with e he
  have hh (y) (hy : y ∈ Ioo w u) : Signs γ (q.D e) (q.T e) q.K θ q.c y :=
    h (show (e,y) ∈ s ×ˢ t from ⟨he,sub ⟨((le_max_left _ _).trans_lt hw).trans hy.1,hy.2⟩⟩)
  exact ⟨fun y hy => (hh y hy).2.2.2.1,decreasing (convex_Ioo _ _) hh,
    increasing hθ (convex_Ioo _ _) hh⟩

end MarkovEquilibrium.Revision.ThreeRoots
