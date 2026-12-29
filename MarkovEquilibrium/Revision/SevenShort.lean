import MarkovEquilibrium.Revision.SevenRepeats
import MarkovEquilibrium.Revision.SevenSlopes
/-! Appendix B.3, Steps 2 and 3. Bounding V₂ and determining the
ratios on the short return. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Policy
open Shock Game Game.Scalar Set
set_option maxHeartbeats 2200000
variable (p : Policy) {x : ℝ}

def V (x : ℝ) := p.Z₁ a x
def W (x : ℝ) := 3/4 * p.Z₂ a x
def Y (x : ℝ) := p.L b (min x ell)

lemma rho_lt : ρ ≤ 1/50 := by norm_num [ρ,α,P]
lemma interval (hx : x ∈ p.S) : x ∈ Icc lo 6 := ⟨lr.le.trans hx.2.1,hx.2.2⟩

lemma W_le (hx : x ∈ p.S) : p.W x ≤ 40 := by
  have h : ∃ b, ∀ i ∈ p.S, p.W i - 40 ≤ b := by
    obtain ⟨K,hK⟩ := p.bound
    exact ⟨3/4*K,fun i hi => by unfold W; linarith only [(hK hi.1).2]⟩
  apply sub_nonpos.mp
  refine discount p.S (fun i => p.W i - 40) h ?_ x hx
  intro n hn ih i hi
  have h₁ := ih _ (p.at_a hi.1 aa hi.2).1
  have h₂ := ih _ (p.after_b hi).1
  unfold W at h₁ h₂ ⊢
  have d0 := p.step hi.1 ad
  have b0 := p.step d0 db
  have dbd : p.Z₂ d (p.L d i) ≤ 44 + 2*n := by
    linarith only [p.d₂ d0,p.b₂ b0,Bd_le (p.drange hi),Bb' (p.b_bounds hi).1,h₂,hn]
  have hρ := mul_le_mul rho_lt dbd (p.nn₂ d0) (show (0:ℝ) ≤ 1/50 by norm_num)
  linarith only [p.eq67b hi,sigma_le (p.interval hi),h₁,hρ,hn]

lemma eq66 (hx : x ∈ p.reach b) : p.Z₂ b x = 6/5 * (p.W (p.L a x) - H x) := by
  rw [p.b₂ hx,H,W]; ring

lemma b_small (hx : x ∈ p.S) : p.L b (p.L d x) < ell := by
  have hb := p.step (p.step hx.1 ad) db
  have lim : H (p.L b (p.L d x)) ≤ 40 := by
    linarith only [p.nn₂ hb,p.eq66 hb,p.W_le (p.after_b hx).1]
  apply lt_of_not_ge
  intro h
  have mem : p.L b (p.L d x) ∈ Icc lo 6 :=
    ⟨lr.le.trans (p.brange hx).1,(p.brange hx).2⟩
  exact (not_lt.mpr lim) (H_ell.trans_le
    (H_mono.monotoneOn ⟨lo_ell.le,ell_six.le⟩ mem h))

lemma eq_d (hx : x ∈ p.S) : p.L d x = min x ell := by
  refine le_antisymm (le_min (p.d_bounds hx).2 (le_of_not_gt ?_)) (p.d_bounds hx).1
  intro h
  have hd := p.step hx.1 ad
  have hz := p.down hd db ((p.b_small hx).trans h)
  linarith only [p.d₂ hd,p.nn₂ hd,hz,Bd' h]

lemma eq_b (hx : x ∈ p.S) : p.L b (p.L d x) = p.Y x := congrArg _ (p.eq_d hx)

lemma yy (hx : x ∈ p.S) : p.Y x ∈ Ico lo ell := by
  rw [← p.eq_b hx]
  exact ⟨lr.le.trans (p.brange hx).1,p.b_small hx⟩

lemma short (hx : x ∈ p.S) : p.L a (p.Y x) ∈ p.S ∧ p.Y x ≤ p.L a (p.Y x) ∧
    (p.Y x < p.L a (p.Y x) → p.V (p.L a (p.Y x)) = 0) := by
  rw [← p.eq_b hx]
  exact p.after_b hx

lemma bmem (hx : x ∈ p.S) : p.Y x ∈ p.reach b :=
  (p.eq_b hx) ▸ p.step (p.step hx.1 ad) db

lemma eq68 (hx : x ∈ p.S) :
    p.V x = F p.z x (p.Y x) + 1/4*p.V (p.L a x) +
      ρ * (9/10)^2 * p.V (p.L a (p.Y x)) := by
  unfold V F
  rw [p.eq67a hx,p.d₁ (p.step hx.1 ad),p.eq_b hx,p.b₁ (p.bmem hx),p.eq_d hx]
  change _ + _ + ρ * (A d (min x ell) + _) + _ = _
  ring

lemma eq69 (hx : x ∈ p.S) :
    p.W x = 3/4 * Q x + 1/4 * p.W (p.L a x) +
      ρ * (9/10)^2 * (p.W (p.L a (p.Y x)) - H (p.Y x)) := by
  change 3/4 * p.Z₂ a x = _ + 1/4 * (3/4*p.Z₂ a (p.L a x)) + _
  rw [p.eq67b hx,p.d₂ (p.step hx.1 ad),p.eq_b hx,p.eq66 (p.bmem hx),p.eq_d hx,Q]
  ring

end MarkovEquilibrium.Revision.Seven.Policy
