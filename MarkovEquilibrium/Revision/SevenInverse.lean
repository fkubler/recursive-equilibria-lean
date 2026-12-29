import MarkovEquilibrium.Revision.SevenDeriv

/-! Local inversion at the three return points, followed by inversion
of the floor as a function of the first ratio. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven
open Model Shock Filter Topology
set_option maxHeartbeats 2200000

lemma solve {f g : ℝ → ℝ} {a b u v : ℝ}
    (hf : HasStrictDerivAt f u b) (hu : u ≠ 0) (hg : HasStrictDerivAt g v a)
    (he : f b = g a) :
    ∃ k : ℝ → ℝ, k a = b ∧ HasStrictDerivAt k (u⁻¹ * v) a ∧
      ∀ᶠ t in 𝓝 a, f (k t) = g t := by
  let inv := hf.localInverse f u b hu
  have hl : inv (f b) = b := (hf.hasStrictFDerivAt_equiv hu).eventually_left_inverse.self_of_nhds
  have hr : ∀ᶠ y in 𝓝 (f b), f (inv y) = y :=
    (hf.hasStrictFDerivAt_equiv hu).eventually_right_inverse
  have hd : HasStrictDerivAt inv u⁻¹ (f b) := hf.to_localInverse hu
  rw [he] at hl hr hd
  exact ⟨inv ∘ g,hl,hd.comp a hg, hg.hasDerivAt.continuousAt.eventually hr⟩

def dX := (φ' (11898873/10000000))⁻¹ * φ' 1
def dy := (B' b (92/100))⁻¹ * (-(9/10) * σ' 1)
def dz := (B' f (7/10))⁻¹ * (-(9/10) * (9/10 * (σ' (11898873/10000000) * dX)))
def slope := φ' 1 + ρ * (9/10 * (A' b (92/100) v₀ * dy)) + δ * (9/10 * (A' f (7/10) * dz))

lemma positive_slope : 0 < slope := by
  norm_num [slope,dy,dz,dX,φ',σ',ρ,α,δ,A',B',m',m,C,κ,u,floor,v₀,P]

theorem returns :
    ∃ X y z : ℝ → ℝ, X 1 = 11898873/10000000 ∧ y 1 = 92/100 ∧ z 1 = 7/10 ∧
      HasStrictDerivAt X dX 1 ∧ HasStrictDerivAt y dy 1 ∧ HasStrictDerivAt z dz 1 ∧
      ∀ᶠ t in 𝓝 (1:ℝ), φ (X t) = φ t ∧ B b (y t) + 9/10 * σ t = 0 ∧
        B f (z t) + 9/10 * D (X t) = 0 := by
  obtain ⟨X,hX,hX',pX⟩ := solve (dφ (show (0:ℝ) < 11898873/10000000 by norm_num))
    (by norm_num [φ',A',m',m,C,κ,u,floor,α,P]) (dφ one_pos) base.e₂
  obtain ⟨y,hy,hy',py⟩ := solve (dB b (show (0:ℝ) < 92/100 by norm_num))
    (by norm_num [B',m',m,C,κ,u,floor]) ((dσ one_pos).const_mul (-(9/10)))
    (by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left base.e₃)
  have hd : HasStrictDerivAt σ (σ' (11898873/10000000)) (X 1) := by
    rw [hX]; exact dσ (by norm_num)
  have hD : HasStrictDerivAt (fun t => D (X t)) (9/10 * (σ' (11898873/10000000) * dX)) 1 := by
    have hh := (hasStrictDerivAt_const (1:ℝ) (B g 1)).add ((hd.comp 1 hX').const_mul (9/10))
    rw [zero_add] at hh
    exact hh
  obtain ⟨z,hz,hz',pz⟩ := solve (dB f (show (0:ℝ) < 7/10 by norm_num))
    (by norm_num [B',m',m,C,κ,u,floor]) (hD.const_mul (-(9/10)))
    (by rw [neg_mul,hX]; exact eq_neg_of_add_eq_zero_left base.e₄)
  refine ⟨X,y,z,hX,hy,hz,hX',hy',hz',?_⟩
  filter_upwards [pX,py,pz] with t ht ht' ht''
  exact ⟨ht,by rw [ht', neg_mul, neg_add_cancel],by rw [ht'',neg_mul,neg_add_cancel]⟩

end MarkovEquilibrium.Revision.Seven
