import MarkovEquilibrium.Revision.SevenCost

/-! The inverse short-return graph. We avoid numerical inversion by
bracketing the unique zero in the second variable. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Game.Scalar
open Set Shock
set_option maxHeartbeats 3200000
variable {x y z r : ℝ} {Γ : ℝ → ℝ}

def Graph (z : ℝ) (Γ : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc lo top, ∃ t ∈ Icc lo ell, F z x t = 0 ∧ Γ x = H t

lemma H_strict : StrictMonoOn H (Icc lo ell) := H_mono.mono (fun _ h => low_six h)

lemma F_y (z x : ℝ) : StrictMonoOn (F z x) (Icc lo ell) := by
  intro y hy t ht lt
  rw [F_eq,F_eq]
  linarith only [G_mono hy ht lt]

lemma F_diag (z : ℝ) : StrictMonoOn (fun x => F z x x) (Icc lo ell) := by
  intro x hx y hy lt
  have sub := Icc_subset_Icc (le_refl lo) (show ell ≤ top by norm_num [ell,top])
  dsimp only
  rw [F_eq,F_eq]
  linarith only [G_diff hx hy lt.le,(J_diff (sub hx) (sub hy) lt.le).1,lt]

lemma F_high (z y : ℝ) : StrictMonoOn (fun x => F z x y) (Icc top 6) := by
  obtain ⟨t,ht,pt⟩ := poly_root
  have sub := Icc_subset_Icc (ht.2.trans (show 111/100 ≤ top by norm_num [top])) (le_refl 6)
  intro x hx w hw lt
  dsimp only
  rw [F_eq,F_eq]
  linarith only [J_up ht.1 pt (sub hx) (sub hw) lt]

theorem graph (hz : z ∈ Icc 0.69 0.71) : ∃ Γ, Graph z Γ := by
  have cg : ContinuousOn G (Icc lo ell) :=
    fun _ ht => (dG _ ht).continuousAt.continuousWithinAt
  have gl : G lo < -1 := by norm_num [G,A,m,C,floor,κ,u,P,ρ,α,v₀,lo]
  have gu : 2 < G ell := by norm_num [G,A,m,C,floor,κ,u,P,ρ,α,v₀,ell]
  have exist (x) (hx : x ∈ Icc lo top) : ∃ t ∈ Icc lo ell, F z x t = 0 := by
    have ex : -(J x + fee z) ∈ Icc (G lo) (G ell) := by
      obtain ⟨a,b⟩ := J_bound hx
      obtain ⟨c,d⟩ := fee_bound hz
      constructor <;> linarith
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc lo_ell.le cg ex
    exact ⟨t,ht,by rw [F_eq,e]; ring⟩
  choose! t ht eq using exist
  exact ⟨fun x => H (t x),fun x hx => ⟨t x,ht x hx,eq x hx,rfl⟩⟩

namespace Graph
variable (g₀ : Graph z Γ)
include g₀

lemma sign (hx : x ∈ Icc lo top) (hy : y ∈ Icc lo ell) :
    F z x y < 0 ↔ H y < Γ x := by
  obtain ⟨t,ht,e,k⟩ := g₀ x hx
  rw [← e,k,(F_y z x).lt_iff_lt hy ht,H_strict.lt_iff_lt hy ht]

lemma zero (hx : x ∈ Icc lo top) (hy : y ∈ Icc lo ell) :
    F z x y = 0 ↔ H y = Γ x := by
  obtain ⟨t,ht,e,k⟩ := g₀ x hx
  rw [← e,k]
  exact ⟨fun he => congrArg H ((F_y z x).injOn hy ht he),
    fun he => congrArg (F z x) (H_strict.injOn hy ht he)⟩

lemma pos (hx : x ∈ Icc lo top) (hy : y ∈ Icc lo ell) :
    0 < F z x y ↔ Γ x < H y := by
  rw [← not_le,← not_le,le_iff_lt_or_eq,le_iff_lt_or_eq,(g₀.sign hx hy),(g₀.zero hx hy)]

lemma less (hx : x ∈ Icc lo top) (hy : y ∈ Icc lo top) (h : J y < J x) : Γ x < Γ y := by
  obtain ⟨t,ht,e,k⟩ := g₀ x hx
  rw [k,← g₀.sign hy ht,F_eq]
  rw [F_eq] at e
  linarith only [h,e]

lemma increasing (hr : r ∈ Icc (109/100:ℝ) (111/100)) (pr : poly r = 0) :
    StrictMonoOn Γ (Icc lo r) := by
  have sub := Icc_subset_Icc (le_refl lo) (hr.2.trans (show 111/100 ≤ top by norm_num [top]))
  exact fun _ hx _ hy lt => g₀.less (sub hx) (sub hy) (J_down hr pr hx hy lt)

lemma decreasing (hr : r ∈ Icc (109/100:ℝ) (111/100)) (pr : poly r = 0) :
    StrictAntiOn Γ (Icc r top) := by
  have sub := Icc_subset_Icc ((show lo ≤ 109/100 by norm_num [lo]).trans hr.1) (le_refl top)
  intro x hx y hy lt
  exact g₀.less (sub hy) (sub hx) (J_up hr.1 pr ⟨hx.1,(top_six (sub hx)).2⟩
    ⟨hy.1,(top_six (sub hy)).2⟩ lt)

/-- (G2). The short-return slope in H-units exceeds 1/50.
The slope of J is at least -0.016 and that of Q exceeds 0.82. -/
lemma gap : StrictAntiOn (fun x => Γ x - Q x) (Icc ell top) := by
  intro x hx y hy lt
  have sub := Icc_subset_Icc lo_ell.le (le_refl top)
  obtain ⟨s,hs,e,a⟩ := g₀ x (sub hx)
  obtain ⟨t,ht,d,b⟩ := g₀ y (sub hy)
  have q := Q_diff (top_six (sub hx)) (top_six (sub hy)) lt.le
  dsimp only
  rw [a,b]
  rcases le_total s t with st|st
  · rw [F_eq] at e d
    linarith only [e,d,lt,q,(J_diff (sub hx) (sub hy) lt.le).1,G_diff hs ht st,H_diff hs ht st]
  · linarith only [H_strict.monotoneOn ht hs st,q,lt]

lemma match_X : Γ Xhat = Γ 1 := by
  obtain ⟨t,ht,e,k⟩ := g₀ 1 (by norm_num [lo,top,mem_Icc])
  rw [k,eq_comm,← g₀.zero (x := Xhat) (by norm_num [lo,top,Xhat,mem_Icc]) ht]
  have eq : φ Xhat = φ 1 := base.e₂
  rw [F,min_eq_right (by norm_num [Xhat,ell] : ell ≤ Xhat),eq]
  rwa [F,min_eq_right (by norm_num [ell] : ell ≤ 1)] at e

lemma reference (hz : z ∈ Icc 0.69 0.71) :
    (Γ 1 < Q 1 ↔ z < 0.7) ∧ (Q 1 < Γ 1 ↔ 0.7 < z) := by
  have l : (1:ℝ) ∈ Icc lo top := by norm_num [lo,top,mem_Icc]
  have h : (92/100:ℝ) ∈ Icc lo ell := by norm_num [lo,ell,mem_Icc]
  have r : (0.7:ℝ) ∈ Icc 0.69 0.71 := by norm_num [mem_Icc]
  have d : F 0.7 1 (92/100) = 0 := by
    rw [F,min_eq_right (by norm_num [ell] : ell ≤ 1)]
    change φ 1 + ρ * L v₀ (92/100) + δ * R 0.7 = 0
    rw [show (0.7 : ℝ) = 7/10 by norm_num]
    exact base.e₁
  have a : Q 1 = H (92/100) := by
    have e : B b (92/100) + 9/10 * σ 1 = 0 := base.e₃
    have eq : B Shock.d ell = 0 := by norm_num [ell,B,m,C,κ,u,floor]
    rw [Q,min_eq_right (by norm_num [ell] : ell ≤ 1),eq,mul_zero,add_zero,H]
    linarith only [e]
  rw [a,← g₀.pos l h,← g₀.sign l h,F_eq]
  rw [F_eq] at d
  constructor
  · rw [← fee_anti.lt_iff_lt r hz]; constructor <;> intro k <;> linarith only [d,k]
  · rw [← fee_anti.lt_iff_lt hz r]; constructor <;> intro k <;> linarith only [d,k]

end Graph
end MarkovEquilibrium.Revision.Seven.Game.Scalar
