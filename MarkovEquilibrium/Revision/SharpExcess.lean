import MarkovEquilibrium.Revision.SharpSolution

/-! Strictness of the single B adjustment locally fixes the demand
formula at *all* nearby prices. This applies also off equilibrium,
permitting differentiation of actual excess supplies. -/
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots.Setup
open Model Branch FinitePrimitives Filter Topology Real Set
attribute [local simp] Matrix.cons_val_two
set_option maxHeartbeats 480000
variable {γ ι : ℝ} (q : Setup γ ι)


def StrictB (N : FiniteEconomy I I) (p : Triple) (c ν : Plan) : Prop :=
  0 < ν 1 1 ∧ ∀ h t, (h,t) ≠ ((1:I),(1:I)) → 0 < finiteWealth N h p (c h) t

lemma actual_demand {N : FiniteEconomy I I} {w : Triple} {c : Plan}
    (hc : IsFiniteClearing N (expPrice w).val c) : demand N (expPrice w) = c := by
  funext h
  exact ((((finite_demand_from_primitives N).2 (expPrice w)).2.2.1 h _).mp (hc.2.1 h)).symm

open Generic in
lemma stable_B {N : FiniteEconomy I I} {w : Triple} {c ν : Plan}
    (hk : FiniteKKT N (expPrice w).val c ν) (hc : IsFiniteClearing N (expPrice w).val c)
    (hb : StrictB N (expPrice w).val c ν) :
    ∀ᶠ u in 𝓝 w, ∃ ξ, FiniteKKT N (expPrice u).val (demand N (expPrice u)) ξ ∧
      StrictB N (expPrice u).val (demand N (expPrice u)) ξ := by
  have hd (u : Triple) : Dmd N (1,u) = demand N (expPrice u) := by rw [Dmd,map_ref]
  have hd' := (hd w).trans (actual_demand hc)
  have hm : mult N (1,w) = ν := by
    rw [mult,hd',map_ref]
    exact (finiteKKT_nu_canonical _ _ _ _ hk).symm
  have hv : ∀ᶠ z in 𝓝 ((1:Triple),w), ∀ h t, (h,t) ≠ ((1:I),(1:I)) →
      0 < finiteWealth N h (expPrice z.2).val (Dmd N z h) t := by
    apply eventually_all.mpr
    intro h
    apply eventually_all.mpr
    intro t
    by_cases he : (h,t) = ((1:I),(1:I))
    · exact Eventually.of_forall fun _ h => False.elim (h he)
    have hw : Continuous (fun z => finiteWealth N h (expPrice z.2).val (Dmd N z h) t) := by
      unfold finiteWealth
      apply continuous_finset_sum
      intro n _
      by_cases ha : N.tree.Ancestor t n
      · simp only [if_pos ha]
        exact ((continuous_apply n).comp (continuous_subtype_val.comp
          (exp_cont.comp continuous_snd))).mul
          (((continuous_apply n).comp ((continuous_apply h).comp (dmd_cont N))).sub continuous_const)
      · simp only [if_neg ha]
        exact continuous_const
    have hw' : 0 < finiteWealth N h (expPrice w).val (Dmd N (1,w) h) t := by
      rw [hd']
      exact hb.2 h t he
    have hwc := hw.continuousAt (x := ((1:Triple),w))
    filter_upwards [hwc.eventually (lt_mem_nhds hw')] with z hz _
    exact hz
  have hp : ∀ᶠ z in 𝓝 ((1:Triple),w), 0 < mult N z 1 1 :=
    (mult_cont N 1 1).continuousAt.eventually (lt_mem_nhds (by dsimp only; rw [hm]; exact hb.1))
  have ht : Tendsto (fun u => ((1:Triple),u)) (𝓝 w) (𝓝 ((1:Triple),w)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually hp,ht.eventually hv] with u hu hv
  refine ⟨mult N (1,u),?_,hu,?_⟩
  · simpa only [mult,hd,map_ref] using KKT N (1,u)
  · rw [← hd]
    exact hv

def Xlog (γ : ℝ) (w : Triple) := priceRoot γ (expPrice w).val
def Ylog (γ : ℝ) (w : Triple) := Xlog γ w 1 / Xlog γ w 2

lemma Xpos (γ : ℝ) (w : Triple) (t : I) : 0 < Xlog γ w t :=
  rpow_pos_of_pos ((expPrice w).property t) _
lemma Ypos (γ : ℝ) (w : Triple) : 0 < Ylog γ w := div_pos (Xpos γ w _) (Xpos γ w _)

lemma Xdiff (γ : ℝ) (w : Triple) (t : I) :
    ContDiffAt ℝ 1 (fun u => Xlog γ u t) w :=
  ((contDiffAt_pi.mp (contDiffAt_id (x := w)) t).exp).rpow_const_of_ne ((expPrice w).property t).ne'
lemma Ydiff (γ : ℝ) (w : Triple) : ContDiffAt ℝ 1 (Ylog γ) w :=
  (Xdiff γ w 1).div (Xdiff γ w 2) (Xpos γ w 2).ne'

def Btail (γ ε y : ℝ) := (y^γ+ε)/(1+y^(γ-1))

lemma Bsmooth (γ : ℝ) {ε y : ℝ} (hy : 0 < y) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Btail γ p.1 p.2) (ε,y) :=
  ((contDiffAt_snd.rpow_const_of_ne hy.ne').add contDiffAt_fst).div
    (contDiffAt_const.add (contDiffAt_snd.rpow_const_of_ne hy.ne'))
    (add_pos one_pos (rpow_pos_of_pos hy _)).ne'

lemma Bformula {ε y a b : ℝ} (hy : 0 < y)
    (h₁ : y*a = b) (h₂ : y^γ*(a-1)+(b-ε) = 0) :
    a = Btail γ ε y / y ∧ b = Btail γ ε y := by
  have hn := (add_pos one_pos (rpow_pos_of_pos hy (γ-1))).ne'
  have he : b = Btail γ ε y := by
    rw [Btail,eq_div_iff hn]
    rw [← mul_power γ hy,← h₁] at h₂ ⊢
    linear_combination h₂
  exact ⟨(eq_div_iff hy.ne').mpr (by rw [mul_comm,h₁,he]),he⟩

end MarkovEquilibrium.Revision.ThreeRoots.Setup
