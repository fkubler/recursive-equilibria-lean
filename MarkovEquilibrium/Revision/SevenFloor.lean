import MarkovEquilibrium.Revision.SevenInverse

noncomputable section
namespace MarkovEquilibrium.Revision.Seven
open Model Shock Filter Topology
set_option maxHeartbeats 2600000

def coef (y : ℝ) := ρ * (9/10 * (m b y / y^3))
def errorAt (x y z : ℝ) := φ x + ρ * L v₀ y + δ * R z
def changeFloor (x y z : ℝ) := v₀ + errorAt x y z / coef y

lemma calc_floor (x y z : ℝ) (hc : coef y ≠ 0) :
    φ x + ρ * L (changeFloor x y z) y + δ * R z = 0 := by
  have h := div_mul_cancel₀ (errorAt x y z) hc
  unfold changeFloor
  generalize errorAt x y z / coef y = t at h ⊢
  unfold errorAt coef L at h
  unfold L
  simp only [A, floor] at h ⊢
  linear_combination -h

lemma varies {y z : ℝ → ℝ} (hy : y 1 = 92/100) (hz : z 1 = 7/10)
    (hy' : HasStrictDerivAt y dy 1) (hz' : HasStrictDerivAt z dz 1) :
    let V := fun t => changeFloor t (y t) (z t)
    V 1 = v₀ ∧ map V (𝓝 1) = 𝓝 v₀ := by
  let U := fun t => errorAt t (y t) (z t)
  let W := fun t => coef (y t)
  have hw : 0 < W 1 := by
    unfold W coef
    rw [hy]
    norm_num [ρ,α,P,m,u,κ]
  have hu : U 1 = 0 := by
    unfold U
    rw [hy,hz]
    exact base.e₁
  have dL : HasStrictDerivAt (fun t => L v₀ (y t)) (9/10 * (A' b (92/100) v₀ * dy)) 1 := by
    have ha : HasStrictDerivAt (fun t => A b t v₀) (A' b (92/100) v₀) (y 1) := by
      rw [hy]; exact dA _ (by norm_num) _
    have h := (hasStrictDerivAt_const (1:ℝ) (A d (921/1000))).add ((ha.comp 1 hy').const_mul (9/10))
    rw [zero_add] at h
    exact h
  have dR : HasStrictDerivAt (fun t => R (z t)) (9/10 * (A' f (7/10) * dz)) 1 := by
    have ha : HasStrictDerivAt (fun t => A f t) (A' f (7/10)) (z 1) := by
      rw [hz]; exact dA _ (by norm_num)
    have h := (hasStrictDerivAt_const (1:ℝ) (A e (4/5))).add ((ha.comp 1 hz').const_mul (9/10))
    rw [zero_add] at h
    exact h
  have dU : HasStrictDerivAt U slope 1 :=
    ((dφ one_pos).add (dL.const_mul ρ)).add (dR.const_mul δ)
  have dW := (((((dm b (y 1)).div (hasStrictDerivAt_pow 3 (y 1))
    (by rw [hy]; norm_num)).const_mul (9/10)).const_mul ρ).comp 1 hy')
  change HasStrictDerivAt W _ 1 at dW
  have dV := (hasStrictDerivAt_const (1:ℝ) v₀).add (dU.div dW hw.ne')
  have hV : v₀ + U 1 / W 1 = v₀ := by rw [hu,zero_div,add_zero]
  refine ⟨hV,?_⟩
  exact (dV.map_nhds_eq (by rw [hu,zero_mul,sub_zero,zero_add]
                            exact (div_pos (mul_pos positive_slope hw) (pow_pos hw _)).ne')).trans
    (congrArg _ hV)

end MarkovEquilibrium.Revision.Seven
