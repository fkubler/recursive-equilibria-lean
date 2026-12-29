import MarkovEquilibrium.Revision.SharpCusp

/-! Appendix B.4. Derivative rules for the limiting wealth functions.
The numerator of the derivative of (r/z)^γ m is z m' − γ z' m.
At the cusp the two ratios f and g have the same value and derivative. -/
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots
open Filter Set Topology
set_option maxHeartbeats 3200000

def f (γ d K y : ℝ) := y*(1+d-φ γ y)/K
def g (γ t y : ℝ) := 1-t*ψ γ y
def Abar (γ d t K θ D y : ℝ) :=
  θ*(D-ψ γ y)+(1-θ)*(g γ t y-f γ d K y)/t
def Aeff (γ d t K θ D y : ℝ) :=
  (1/f γ d K y)^γ * Abar γ d t K θ D y
def Ceff (γ d t K θ _D y : ℝ) :=
  (θ/(g γ t y-(1-θ)*f γ d K y))^γ *
    (d*y^γ+ψ γ y+(1-θ)/t*f γ d K y)

variable {γ d t K θ D y ι : ℝ}

namespace Eff

lemma quotient {z m : ℝ → ℝ} {r a b : ℝ} (γ : ℝ) (hr : 0 < r)
    (hz : 0 < z y) (dz : HasDerivAt z a y) (dm : HasDerivAt m b y) :
    HasDerivAt (fun x => (r/z x)^γ*m x)
      (((r/z y)^γ/z y) * (z y*b - γ*a*m y)) y := by
  have h := div_pos hr hz
  convert ((((hasDerivAt_const y r).div dz hz.ne').rpow_const
    (p := γ) (Or.inl h.ne')).mul dm) using 1
  rw [← mul_power γ h]
  field_simp
  <;> ring

lemma W_sign (hg : 2 < γ) (ht : 0 < t) (hθ : 0 < θ) (h : γ*t*D < 1)
    (hy : 0 ≤ y) :
    (1-t*y) * (θ*(-1)) - γ*(-t)*(θ*(D-y)) < 0 := by
  have a : γ*t*D -1 - (γ-1)*t*y < 0 := by
    have b := mul_nonneg (mul_pos (show 0 < γ-1 by linarith) ht).le hy
    linarith
  linarith only [mul_neg_of_pos_of_neg hθ a]

end Eff

theorem W2_anti (hg : 2 < γ) (ht : 0 < t) (hθ : 0 < θ) (hd : 0 < D) (h : γ*t*D < 1) :
    StrictAntiOn (fun v => (1/(1-t*v))^γ * (θ*(D-v))) (Icc 0 D) := by
  have lt : t*D < 1 := by linarith only [h,mul_pos (show 0 < γ-1 by linarith) (mul_pos ht hd)]
  have p (v) (hv : v ∈ Icc (0:ℝ) D) : 0 < 1-t*v :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left hv.2 ht.le).trans_lt lt)
  have dv (v) (hv : v ∈ Icc (0:ℝ) D) :=
    Eff.quotient (z := fun x => 1-t*x) (m := fun x => θ*(D-x))
      (y := v) γ one_pos (p v hv)
      (((hasDerivAt_id' v).const_mul t).const_sub (1:ℝ))
      (((hasDerivAt_id' v).const_sub D).const_mul θ)
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun v hv => (dv v hv).continuousAt.continuousWithinAt
  intro v hv
  have he := interior_subset hv
  rw [(dv v he).deriv]
  apply mul_neg_of_pos_of_neg
  · exact div_pos (Real.rpow_pos_of_pos (one_div_pos.mpr (p v he)) _) (p v he)
  · simpa using Eff.W_sign hg ht hθ h he.1

namespace Eff

def ph (γ y : ℝ) := (γ-1)*y^(γ-2)/(1+y^(γ-1))^2
def ps (γ y : ℝ) := φ γ y + y*ph γ y
def fp (γ d K y : ℝ) := (1+d-ps γ y)/K
def gp (γ t y : ℝ) := -t*ps γ y

lemma dφ (γ : ℝ) (hy : 0 < y) : HasDerivAt (φ γ) (ph γ y) y := by
  have hy' := Real.rpow_pos_of_pos hy (γ-1)
  have hp := (hasDerivAt_id' y).rpow_const (p := γ-1) (Or.inl hy.ne')
  convert hp.div (hp.const_add 1) (by positivity) using 1
  unfold ph
  rw [show γ-1-1 = γ-2 by ring]
  ring

lemma dψ (γ : ℝ) (hy : 0 < y) : HasDerivAt (ψ γ) (ps γ y) y := by
  simpa only [one_mul] using (hasDerivAt_id' y).mul (dφ γ hy)

lemma df (γ d K : ℝ) (hy : 0 < y) : HasDerivAt (f γ d K) (fp γ d K y) y := by
  convert ((hasDerivAt_id' y).mul ((dφ γ hy).const_sub (1+d))).div_const K using 1
  unfold fp ps
  ring

lemma dg (γ t : ℝ) (hy : 0 < y) : HasDerivAt (g γ t) (gp γ t y) y := by
  simpa only [gp,neg_mul] using ((dψ γ hy).const_mul t).const_sub (1:ℝ)

lemma psi_bounds (γ : ℝ) (hy : 0 < y) : 0 < ψ γ y ∧ ψ γ y < y := by
  have hp := Real.rpow_pos_of_pos hy (γ-1)
  have q : 0 < 1+y^(γ-1) := by positivity
  exact ⟨mul_pos hy (div_pos hp q),
    mul_lt_of_lt_one_right hy ((div_lt_one q).mpr (by linarith))⟩

lemma ps_pos (hg : 2 < γ) (hy : 0 < y) : 0 < ps γ y := by
  have hh : 0 < γ-1 := by linarith
  unfold ps ph φ
  positivity

end Eff
end MarkovEquilibrium.Revision.ThreeRoots
