import MarkovEquilibrium.Revision.SevenReturn
/-! Appendix B.3, equation (67) and forward invariance up to the
short-return bound. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Policy
open Shock Game Set
set_option maxHeartbeats 2200000
variable (p : Policy) {x : ℝ}

lemma eq67_core (Z : Shock → ℝ → ℝ) (J : Shock → ℝ → ℝ)
    (h : ∀ {s x}, x ∈ p.reach s → Z s x =
      J s x + 9/10 * ∑ t, P s t * Z t (p.L t x))
    (hx : x ∈ p.S) :
    Z a x = (J a x + α * J c x) + 1/4 * Z a (p.L a x) +
      ρ * Z d (p.L d x) + δ * Z e (4/5) := by
  have hac := p.at_c hx.2 hx.1 ac
  have hc : x ∈ p.reach c := hac ▸ p.step hx.1 ac
  have hcc := p.at_c hx.2 hc cc
  have ha := h hx.1
  have hr := h hc
  rw [sum_shock,hac,(p.at_e hx).1] at ha
  rw [sum_shock,hcc] at hr
  norm_num [α,ρ,δ,P] at ha hr ⊢
  linarith only [ha,hr]

lemma eq67a (hx : x ∈ p.S) : p.Z₁ a x = φ x + 1/4*p.Z₁ a (p.L a x)
    + ρ * p.Z₁ d (p.L d x) + δ * R p.z := by
  have h := p.eq67_core p.Z₁ (fun s x => A s x v₀) p.rec₁ hx
  rw [p.eq65.1] at h
  exact h

lemma eq67b (hx : x ∈ p.S) : p.Z₂ a x = 3/4*σ x + 1/4*p.Z₂ a (p.L a x)
    + ρ * p.Z₂ d (p.L d x) := by
  have h := p.eq67_core p.Z₂ B p.rec₂ hx
  have hs : 3/4*σ x = B a x + α*B c x := by
    unfold σ
    rw [show P a a = 5/18 by rfl]; ring
  rw [h,p.eq65.2,hs,mul_zero,add_zero]

lemma d_bounds (hx : x ∈ p.S) : p.L d x ∈ Icc (min x ell) x := by
  have hd := p.step hx.1 ad
  refine ⟨le_of_not_gt ?_,p.noRise hx.1 ad (fun h => Ad (hx.2.1.trans h.le))⟩
  intro h
  exact not_lt.mpr (p.noFall hx.1 ad (fun _ => Bd (p.pos hd)
    (h.trans_le (min_le_right _ _)))) (h.trans_le (min_le_left _ _))

lemma b_bounds (hx : x ∈ p.S) : p.L b (p.L d x) ∈ Icc r (p.L d x) := by
  have hd := p.step hx.1 ad
  have hb := p.step hd db
  have hl := (le_min hx.2.1 re.le).trans (p.d_bounds hx).1
  refine ⟨le_of_not_gt ?_,p.noRise hd db (fun h => Ab (hl.trans h.le))⟩
  intro h
  exact not_lt.mpr (p.noFall hd db (fun _ => Bb (p.pos hb) h)) (h.trans_le hl)

lemma drange (hx : x ∈ p.S) : p.L d x ∈ Icc lo 6 :=
  ⟨lr.le.trans ((le_min hx.2.1 re.le).trans (p.d_bounds hx).1),
    (p.d_bounds hx).2.trans hx.2.2⟩

lemma brange (hx : x ∈ p.S) : p.L b (p.L d x) ∈ Icc r 6 :=
  ⟨(p.b_bounds hx).1,(p.b_bounds hx).2.trans (p.drange hx).2⟩

lemma after_b (hx : x ∈ p.S) :
    let y := p.L b (p.L d x)
    p.L a y ∈ p.S ∧ y ≤ p.L a y ∧ (y < p.L a y → p.Z₁ a (p.L a y) = 0) :=
  p.at_a (p.step (p.step hx.1 ad) db) ba (p.brange hx)

end MarkovEquilibrium.Revision.Seven.Policy
