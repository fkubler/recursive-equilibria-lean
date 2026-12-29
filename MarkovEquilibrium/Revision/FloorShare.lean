import MarkovEquilibrium.Revision.Intervals

/-! The sufficient condition (20) for Theorem 5(b). -/
noncomputable section
namespace MarkovEquilibrium.Revision
open Set Model TwoAcyclic TwoPath
variable {S J : Type*} [Fintype S]

theorem share_quadratic {γ E e f x y : ℝ} (hg : 2 < γ) (he : 0 < E)
    (clear : x + y = E) (slack : e + f < E)
    (low : 1/2 - Real.sqrt (γ-1)/γ < e/E)
    (high : 1/2 - Real.sqrt (γ-1)/γ < f/E) :
    0 < x*y/(γ*y+γ*x) + (1/2 - γ*y/(γ*y+γ*x))*(x-e) := by
  have gp : 0 < γ := by linarith
  have den : 0 < γ * E := mul_pos gp he
  have lower : 0 < Real.sqrt (γ-1)*E + γ*(e-E/2) := by
    have h := (lt_div_iff₀ he).mp low
    field_simp at h
    replace h := (div_lt_iff₀ (by positivity : 0 < 2 * γ)).mp h
    linarith
  have upper : 0 < Real.sqrt (γ-1)*E - γ*(e-E/2) := by
    have h := (lt_div_iff₀ he).mp high
    field_simp at h
    replace h := (div_lt_iff₀ (by positivity : 0 < 2 * γ)).mp h
    linarith only [h, mul_lt_mul_of_pos_left slack gp]
  have disc := mul_pos lower upper
  rw [← sq_sub_sq, mul_pow,Real.sq_sqrt (by linarith)] at disc
  have id : 0 < x*y + (γ*E/2 - γ*y)*(x-e) := by
    apply pos_of_mul_pos_right _ (show 0 ≤ 4*(γ-1) by linarith)
    rw [show y = E-x by linarith]
    linarith only [disc, sq_nonneg (2*(γ-1)*x - ((γ/2-1)*E + γ*e))]
  rw [show γ*y+γ*x = γ*E by rw [← clear]; ring]
  apply pos_of_mul_pos_right _ den.le
  field_simp
  linarith only [mul_pos id den]

omit [Fintype S] in
theorem share_signs (d : TwoSharing.Economy S) (eq : d.γ₁ = d.γ₂) (hg : 2 < d.γ₁)
    (low : ∀ s, 1/2 - Real.sqrt (d.γ₁-1)/d.γ₁ < d.e₁ s / d.E s)
    (high : ∀ s, 1/2 - Real.sqrt (d.γ₁-1)/d.γ₁ < d.e₂ s / d.E s) :
    d.FloorSigns univ (fun _ => 1/2) := by
  intro s k _
  have h₁ := share_quadratic hg (d.hE s) (d.clear s k) (d.slack s) (low s) (high s)
  have h₂ := share_quadratic hg (d.hE s)
    (show d.c₂ s k + d.c₁ s k = d.E s by rw [add_comm,d.clear])
    (show d.e₂ s + d.e₁ s < d.E s by rw [add_comm]; exact d.slack s)
    (high s) (low s)
  unfold TwoSharing.Economy.D TwoSharing.Economy.χ
  rw [← eq]
  refine ⟨h₁,?_⟩
  rw [mul_comm (d.c₂ s k) (d.c₁ s k),add_comm (d.γ₁*d.c₁ s k)] at h₂
  have sum : d.γ₁*d.c₁ s k/(d.γ₁*d.c₂ s k+d.γ₁*d.c₁ s k) +
      d.γ₁*d.c₂ s k/(d.γ₁*d.c₂ s k+d.γ₁*d.c₁ s k) = 1 := by
    have hd := d.denom_pos s k
    rw [←eq] at hd
    rw [← add_div,add_comm,div_self hd.ne']
  linarith only [h₂,congrArg (fun z => z*(d.c₂ s k - d.e₂ s)) sum]

/-- Global constant selector under the share condition. Endpoint
construction follows the selection proof in TwoTheorem. -/
theorem share_selection (d : TwoSharing.Economy S) [Nonempty S]
    (row : ∀ s, ∑ t, d.P s t = 1)
    (h : d.FloorSigns univ (fun _ => 1/2)) :
    ∃ H : S → Band, ∀ s, d.data.Solves s H := by
  obtain ⟨ψ,φ,_,_,hpos,hψ,hφ,hg⟩ := d.local_factors convex_univ
    (η := fun _ => 1/2) continuous_const (fun _ => by norm_num) h
  obtain ⟨M,hm,hcap⟩ := d.cap_exists
  have hβ := mul_nonneg d.hβ.le hm
  have hx : ∀ s, ∃ x, d.g₁ s x < -(d.β*M) := fun s => d.data.short₁ s _
  have hy : ∀ s, ∃ y, d.g₂ s y < -(d.β*M) := fun s => d.data.short₂ s _
  choose x hxl using hx
  choose y hyr using hy
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  have low : ∀ s, d.g₁ s (x i) + d.β*M < 0 := by
    intro s
    have he := hi s (Finset.mem_univ _)
    have hf := (hg s).2.1.monotoneOn (mem_univ _) (mem_univ _) he
    have hr : ψ (x i) * d.g₁ s (x i) < ψ (x i) * (-(d.β*M)) := hf.trans_lt
      ((mul_lt_mul_of_pos_left (hxl s) (hpos (x s)).1).trans_le
        (mul_le_mul_of_nonpos_right (hψ he) (neg_nonpos.mpr hβ)))
    linarith only [lt_of_mul_lt_mul_left hr (hpos _).1.le]
  have high : ∀ s, d.g₂ s (y j) + d.β*M < 0 := by
    intro s
    have he := hj s (Finset.mem_univ _)
    have hf := (hg s).2.2.antitoneOn (mem_univ _) (mem_univ _) he
    have hr : φ (y j) * d.g₂ s (y j) < φ (y j) * (-(d.β*M)) := hf.trans_lt
      ((mul_lt_mul_of_pos_left (hyr s) (hpos (y s)).2).trans_le
        (mul_le_mul_of_nonpos_right (hφ he) (neg_nonpos.mpr hβ)))
    linarith only [lt_of_mul_lt_mul_left hr (hpos _).2.le]
  exact d.selection_local row (d.separate i _ _ (by linarith [low i]) (by linarith [high i]))
    ⟨hm,hm⟩ hcap low high hpos hψ hφ (fun s =>
      ⟨(hg s).2.1.mono (subset_univ _), (hg s).2.2.mono (subset_univ _)⟩)

/-- Theorem 5(b) under (20), in terms of primitive endowments alone. -/
theorem theorem5b_share [Countable J] [TopologicalSpace S] [DiscreteTopology S]
    (M : Economy Bool S) (T : EventTree M J)
    (eq : M.gamma false = M.gamma true) (hg : 2 < M.gamma false)
    (share : ∀ h s, 1/2 - Real.sqrt (M.gamma false - 1)/M.gamma false <
      M.floor h s / M.resources s) :
    FiniteMarkov M T (2 * Fintype.card S - 1) := by
  letI : Nonempty S := ⟨T.shock T.root⟩
  obtain ⟨B,sol⟩ := share_selection (econ M) M.transition_sum
    (share_signs (econ M) eq hg (share false) (share true))
  exact finite_of_bands M T B sol

end MarkovEquilibrium.Revision
