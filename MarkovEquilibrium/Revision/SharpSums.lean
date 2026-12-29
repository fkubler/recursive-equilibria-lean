import MarkovEquilibrium.Revision.SharpExcess

/-! Eliminate B's weight and write the excess supply equations explicitly. -/
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots.Setup
open Model Branch FinitePrimitives Filter Topology Real Set
attribute [local simp] Matrix.cons_val_two
set_option maxHeartbeats 2100000
variable {γ ι : ℝ} (q : Setup γ ι)


variable {η ε : ℝ} {i : Bool} {w : Triple} {c ν : Plan}

def initCoeff (ε : ℝ) (i : Bool) := 2 * q.J i + ε

lemma demand_sums (hη : 0 < η) (hε : 0 < ε)
    (hk : FiniteKKT (q.M hη hε i) (expPrice w).val c ν)
    (hb : StrictB (q.M hη hε i) (expPrice w).val c ν) :
    let x := Xlog γ w
    let y := Ylog γ w
    (∑ h, c h 0) = q.initCoeff ε i/x 0 ∧
    (∑ h, c h 1) = (ε+q.K)/x 1+Btail γ ε y/y ∧
    (∑ h, c h 2) = q.Ω/x 2+Btail γ ε y ∧
    c 1 1 = Btail γ ε y/y := by
  let N := q.M hη hε i
  let p := (expPrice w).val
  let x := Xlog γ w
  let y := Ylog γ w
  let r := effectiveQ N ν
  obtain ⟨hp,hc,_,_,hr,hs,hb'⟩ := hk
  have hn (h t : I) (ht : (h,t) ≠ ((1:I),(1:I))) : ν h t = 0 :=
    (mul_eq_zero.mp (hb' h t)).resolve_right (hb.2 h t ht).ne'
  have hr₀ (h : I) : r h 0 = 1 := by
    rw [show r h 0 = 1-ν h 0 from effectiveQ_root N ν h,hn _ _ (by simp),sub_zero]
  have hr₁ (h : I) (he : h ≠ 1) : r h 1 = 1 := by
    rw [show r h 1 = r h 0-ν h 1 from effectiveQ_edge N ν h 1 (show (1:I) ≠ 0 by decide),
      hn _ _ (by simp [he]),sub_zero,hr₀]
  have hr₂ (h : I) : r h 2 = r h 1 := by
    rw [show r h 2 = r h 1-ν h 2 from effectiveQ_edge N ν h 2 (show (2:I) ≠ 0 by decide),
      hn _ _ (by simp),sub_zero]
  have ce (h t : I) : c h t = q.R η ε i h t * r h t ^ (-(1/γ)) / x t := by
    have ht := hs h t
    rw [q.a_eq hη hε] at ht
    exact q.solve (q.R_pos hη hε i h t) (hc _ _) (hp t) (hr _ _) ht
  have hf (h t : I) (he : r h t = 1) : c h t = q.R η ε i h t / x t := by
    rw [ce,he,one_rpow,mul_one]
  have xp (t : I) : 0 < x t := Xpos _ _ _
  have hyp : 0 < y := Ypos _ _
  have h₁ : y*c 1 1 = c 1 2 := by
    rw [ce,ce,hr₂]
    change x 1/x 2 * (η * r 1 1 ^ (-(1/γ)) / x 1) = η * r 1 1 ^ (-(1/γ)) / x 2
    have h1 := (xp 1).ne'
    have h2 := (xp 2).ne'
    field_simp <;> ring
  have h₂ : y^γ*(c 1 1-1)+(c 1 2-ε) = 0 := by
    have he := (mul_eq_zero.mp (hb' 1 1)).resolve_left hb.1.ne'
    rw [finiteWealth] at he
    simp only [show ∀ t, N.tree.Ancestor 1 t ↔ 1 ≤ t from Branch.ancestor 1,
      show ∀ t, (q.M hη hε i).tree.Ancestor 1 t ↔ 1 ≤ t from Branch.ancestor 1,
      q.floor_eq hη hε,Fin.sum_univ_three] at he
    norm_num [e] at he
    have hy : y^γ = p 1 / p 2 := by
      exact (Real.div_rpow (xp 1).le (xp 2).le γ).trans
        (congrArg₂ (· / ·) (recovered γ q.risk_pos (hp 1)) (recovered γ q.risk_pos (hp 2)))
    rw [hy]
    change p 1*(c 1 1 - 1)+p 2*(c 1 2 - ε) = 0 at he
    have h2 : p 2 ≠ 0 := (hp 2).ne'
    field_simp
    linarith only [he]
  obtain ⟨ha,hb⟩ := Bformula hyp h₁ h₂
  refine ⟨?_,?_,?_,ha⟩
  · rw [Fin.sum_univ_three,hf _ _ (hr₀ _),hf _ _ (hr₀ _),hf _ _ (hr₀ _)]
    cases i <;> simp [R,initCoeff,Xlog,x] <;> ring
  · rw [Fin.sum_univ_three,hf 0 _ (hr₁ _ (by decide)),ha,hf 2 _ (hr₁ _ (by decide))]
    change ε/x 1 + Btail γ ε y/y + q.K/x 1 = (ε+q.K)/x 1 + Btail γ ε y/y
    ring
  · rw [Fin.sum_univ_three,hf 0 _ ((hr₂ _).trans (hr₁ _ (by decide))),hb,
      hf 2 _ ((hr₂ _).trans (hr₁ _ (by decide)))]
    change q.θ*q.Ω/x 2 + Btail γ ε y + (1-q.θ)*q.Ω/x 2 = q.Ω/x 2 + Btail γ ε y
    ring


def excess (ε : ℝ) (i : Bool) (w : Triple) : Triple :=
  ![1+q.d+2*ε-q.initCoeff ε i/Xlog γ w 0,
    1+q.d+2*ε-((ε+q.K)/Xlog γ w 1+Btail γ ε (Ylog γ w)/Ylog γ w),
    q.Ω+2*ε-(q.Ω/Xlog γ w 2+Btail γ ε (Ylog γ w))]

lemma actual_excess (hη : 0 < η) (hε : 0 < ε)
    (hk : FiniteKKT (q.M hη hε i) (expPrice w).val c ν)
    (hc : IsFiniteClearing (q.M hη hε i) (expPrice w).val c)
    (hb : StrictB (q.M hη hε i) (expPrice w).val c ν) :
    logResidual (q.M hη hε i) =ᶠ[𝓝 w] q.excess ε i := by
  filter_upwards [stable_B hk hc hb] with u hu
  obtain ⟨ξ,hk',hb'⟩ := hu
  obtain ⟨he₀,he₁,he₂,_⟩ := q.demand_sums hη hε hk' hb'
  funext t
  rw [logResidual,q.resources_eq]
  fin_cases t
  · exact congrArg (_ - ·) he₀
  · exact congrArg (_ - ·) he₁
  · exact congrArg (_ - ·) he₂

lemma excess_smooth (ε : ℝ) (i : Bool) (w : Triple) :
    ContDiffAt ℝ 1 (q.excess ε i) w := by
  have hb : ContDiffAt ℝ 1 (fun u => Btail γ ε (Ylog γ u)) w :=
    (Bsmooth γ (Ypos γ w)).comp (f := fun u => (ε,Ylog γ u)) _ (contDiffAt_const.prodMk (Ydiff γ w))
  apply contDiffAt_pi.mpr
  intro t
  fin_cases t
  · exact contDiffAt_const.sub (contDiffAt_const.div (Xdiff γ w 0) (Xpos γ w 0).ne')
  · exact contDiffAt_const.sub ((contDiffAt_const.div (Xdiff γ w 1) (Xpos γ w 1).ne').add
      (hb.div (Ydiff γ w) (Ypos γ w).ne'))
  · exact contDiffAt_const.sub ((contDiffAt_const.div (Xdiff γ w 2) (Xpos γ w 2).ne').add hb)

end MarkovEquilibrium.Revision.ThreeRoots.Setup
