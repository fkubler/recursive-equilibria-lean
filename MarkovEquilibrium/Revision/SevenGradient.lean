import MarkovEquilibrium.Revision.SevenSlopes

/-! Uniform derivative estimates and the one-dimensional short return. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Game.Scalar
open Shock Set
set_option maxHeartbeats 3200000
variable {l u₀ k x y : ℝ} {f f' : ℝ → ℝ}

lemma above (df : ∀ t ∈ Icc l u₀, HasDerivAt f (f' t) t)
    (hp : ∀ t ∈ Icc l u₀, k ≤ f' t) (hx : x ∈ Icc l u₀) (hy : y ∈ Icc l u₀)
    (lt : x ≤ y) : k*(y-x) ≤ f y - f x :=
  (convex_Icc l u₀).mul_sub_le_image_sub_of_le_deriv
    (fun _ ht => (df _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (df _ (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (hp t (interior_subset ht)).trans_eq (df t (interior_subset ht)).deriv.symm)
    x hx y hy lt

lemma below (df : ∀ t ∈ Icc l u₀, HasDerivAt f (f' t) t)
    (hp : ∀ t ∈ Icc l u₀, f' t ≤ k) (hx : x ∈ Icc l u₀) (hy : y ∈ Icc l u₀)
    (lt : x ≤ y) : f y - f x ≤ k*(y-x) :=
  (convex_Icc l u₀).image_sub_le_mul_sub_of_deriv_le
    (fun _ ht => (df _ ht).continuousAt.continuousWithinAt)
    (fun _ ht => (df _ (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (df t (interior_subset ht)).deriv.trans_le (hp t (interior_subset ht)))
    x hx y hy lt

lemma trim (hx : x ∈ Icc lo 6) : min x ell ∈ Icc lo ell :=
  ⟨le_min hx.1 lo_ell.le,min_le_right _ _⟩
lemma low_six (hx : x ∈ Icc lo ell) : x ∈ Icc lo 6 :=
  ⟨hx.1,hx.2.trans ell_six.le⟩
lemma top_six (hx : x ∈ Icc lo top) : x ∈ Icc lo 6 :=
  ⟨hx.1,hx.2.trans (by norm_num [top])⟩

lemma Bd_slope (hx : x ∈ Icc lo ell) : -0.01 ≤ ρ * B' d x := by
  have xp := pos_lo.trans_le hx.1
  have sq := pow_le_pow_left₀ xp.le hx.2 2
  rw [B'_eq _ xp]
  unfold ell at hx sq
  norm_num [κ,u,floor,ρ,α,P]
  linarith only [sq,hx.2]

lemma Q_diff (hx : x ∈ Icc lo 6) (hy : y ∈ Icc lo 6) (lt : x ≤ y) :
    0.82*(y-x) ≤ Q y - Q x := by
  have h : 0.83*(y-x) ≤ 3/4*σ y - 3/4*σ x := by
    apply above (f := fun t => 3/4*σ t) (f' := fun t => 3/4*σ' t) _ _ hx hy lt
    · exact fun t ht => (dσ (pos_lo.trans_le ht.1)).hasDerivAt.const_mul _
    · intro t ht; linarith only [sigma_slope ht]
  have k : -0.01*(min y ell - min x ell) ≤ ρ*B d (min y ell) - ρ*B d (min x ell) :=
    above (f := fun t => ρ*B d t) (f' := fun t => ρ*B' d t)
      (fun t ht => (dB d (pos_lo.trans_le ht.1)).hasDerivAt.const_mul _)
      (fun _ ht => Bd_slope ht) (trim hx) (trim hy) (min_le_min lt le_rfl)
  have tr : min y ell - min x ell ≤ y - x := by
    rcases le_total x ell with e|e
    · rw [min_eq_left e]; exact sub_le_sub (min_le_left _ _) le_rfl
    · rw [min_eq_right e,min_eq_right (e.trans lt)]; linarith
  unfold Q
  linarith only [h,k,tr]

lemma Q_mono : StrictMonoOn Q (Icc lo 6) := by
  intro x hx y hy lt
  exact sub_pos.mp ((mul_pos (by norm_num) (sub_pos.mpr lt)).trans_le (Q_diff hx hy lt.le))

lemma H_diff (hx : x ∈ Icc lo ell) (hy : y ∈ Icc lo ell) (lt : x ≤ y) :
    H y - H x ≤ 8000000000*(y-x) := by
  apply below (f' := fun t => -(5/6)*B' b t) _ _ hx hy lt
  · exact fun t ht => (dB b (pos_lo.trans_le ht.1)).hasDerivAt.const_mul _
  intro t ht
  have tp := pos_lo.trans_le ht.1
  dsimp only
  rw [B'_eq _ tp]
  have sq := pow_le_pow_left₀ tp.le ht.2 2
  unfold lo ell at ht
  unfold ell at sq
  norm_num [κ,u,floor]
  linarith only [ht.1,ht.2,sq]

def G (y : ℝ) := ρ * (9/10 * A b y v₀)

lemma G_slope (hx : x ∈ Icc lo ell) : 160000000 ≤ ρ * (9/10 * A' b x v₀) := by
  have xp := pos_lo.trans_le hx.1
  apply le_of_mul_le_mul_right _ (pow_pos xp 4)
  rw [mul_assoc ρ,mul_assoc (9/10 : ℝ),A'_eq b xp]
  have lo2 := pow_le_pow_left₀ pos_lo.le hx.1 2
  have hi4 := pow_le_pow_left₀ xp.le hx.2 4
  unfold lo ell at hx
  unfold lo at lo2
  unfold ell at hi4
  norm_num [κ,u,floor,ρ,α,P,v₀]
  linarith only [lo2,hi4,hx.1]

lemma dG (x : ℝ) (hx : x ∈ Icc lo ell) :
    HasDerivAt G (ρ * (9/10 * A' b x v₀)) x :=
  ((dA b (pos_lo.trans_le hx.1) v₀).hasDerivAt.const_mul (9/10)).const_mul ρ

lemma G_diff (hx : x ∈ Icc lo ell) (hy : y ∈ Icc lo ell) (lt : x ≤ y) :
    160000000*(y-x) ≤ G y - G x :=
  above dG (fun _ ht => G_slope ht) hx hy lt

lemma G_mono : StrictMonoOn G (Icc lo ell) := by
  intro x hx y hy lt
  exact sub_pos.mp ((mul_pos (by norm_num) (sub_pos.mpr lt)).trans_le (G_diff hx hy lt.le))

end MarkovEquilibrium.Revision.Seven.Game.Scalar
