import MarkovEquilibrium.Revision.JumpOrder

/-! Appendix C.2. One-sided bounds for the budget residual are obtained
directly with a finite maximum principle. No one-sided limit assumption
or continuity of the policy is needed. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Jump
open Model Filter Real Classical Set
open TwoPath (m c m_pos m_ratio c_cont m_cont)
open scoped Topology
variable {S : Type*} [Fintype S]
variable (M : Economy Bool S) (H : S → Piece)

def R (s : S) (x : ℝ) := F M H true s x - (H s).H₂ x
def flow (s : S) (x : ℝ) := m M true s x * (M.endowment true s - c M true s x)
lemma flow_cont (s : S) : Continuous (flow M s) :=
  (m_cont M true s).mul (continuous_const.sub (c_cont M true s))

lemma other (sol : Consistent M H) (s : S) (x : ℝ) :
    R M H s x = exp x * (H s).H₁ x - F M H false s x := by
  have h := split_value M H sol s x
  unfold U at h
  rw [R]
  linarith

lemma R_fixed (sol : Consistent M H) (s : S) (x : ℝ) :
    R M H s x = factor x ((H s).L x) * R M H s ((H s).L x) := by
  have he : F M H true s x = factor x ((H s).L x) * F M H true s ((H s).L x) := by
    rw [F_rec M H sol true s x,F_rec M H sol true s ((H s).L x)]
    unfold cost
    rw [(H s).idempotent,fe le_rfl]
    ring
  rw [R,R,he,(H s).fixed₂]
  rcases le_or_gt x ((H s).L x) with h|h
  · rw [fe h,one_mul,one_mul]
  · rw [(H s).complementary₂ h,sub_zero,sub_zero]

lemma R_rec (sol : Consistent M H) (s : S) (x : ℝ) (hx : (H s).L x = x) :
    R M H s x = flow M s x + Q M s (fun t => R M H t x) := by
  have h : (H s).H₂ x = m M true s x * (c M true s x - M.floor true s) +
      Q M s (fun t => (H t).H₂ x) := continuation_eq M H sol true s x hx
  rw [R,F_rec M H sol true s x,cost,hx,fe le_rfl,h]
  simp only [flow,Economy.endowment,Q,R,mul_sub,Finset.sum_sub_distrib]
  ring

lemma left_jump (sol : Consistent M H) (s : S) (x z : ℝ)
    (hz : (H s).L z = z) (hx : (H s).L x < x)
    (link : Linked (fun t => (H t).L) z ((H s).L x)) :
    share x z * R M H s z ≤ R M H s x := by
  rw [R,R,(H s).complementary₂ hx,sub_zero]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ ((H s).pos₂ _)) (share_pos _ _).le).trans
    (F_order M H sol true s x z hz link)

lemma right_jump (sol : Consistent M H) (s : S) (x z : ℝ)
    (hz : (H s).L z = z) (hx : x < (H s).L x) (h : z ≤ x)
    (link : Linked (fun t => (H t).L) z ((H s).L x)) :
    R M H s x ≤ R M H s z := by
  have he := F_order M H sol false s x z hz link
  rw [share_one h,one_mul] at he
  rw [other M H sol,other M H sol,(H s).complementary₁ hx,mul_zero]
  exact sub_le_sub (mul_nonneg (exp_pos _).le ((H s).pos₁ _)) he

lemma close {f : ℝ → ℝ} (h : Continuous f) (z : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in 𝓝 z, |f x - f z| < ε := by
  simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (h.continuousAt (x := z)) ε he)

theorem no_upward (sol : Consistent M H) (geo : Geometry (fun s => (H s).L))
    (z : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in 𝓝 z, ∀ s, R M H s (max x z) - R M H s (min x z) ≤ ε := by
  have δ := mul_pos (sub_pos.mpr M.beta_lt_one) he
  have hf : ∀ᶠ x in 𝓝 z, ∀ s, |flow M s x - flow M s z| < (1-M.beta)*ε :=
    eventually_all.mpr fun s => close (flow_cont M s) _ δ
  have hs : ∀ᶠ x in 𝓝 z, ∀ s, |share x z * R M H s z - R M H s z| < ε := by
    apply eventually_all.mpr
    intro s
    simpa only [share_one (le_refl z),one_mul] using
      close ((share_cont z).mul (continuous_const (y := R M H s z))) z he
  have hc : ∀ᶠ x in 𝓝 z, ∀ s,
      |factor x ((H s).L z) * R M H s ((H s).L z) - R M H s z| < ε := by
    apply eventually_all.mpr
    intro s
    have h : Continuous (fun x => factor x ((H s).L z)) := by unfold factor; fun_prop
    simpa only [← R_fixed M H sol s z] using
      close (h.mul (continuous_const (y := R M H s ((H s).L z)))) z he
  filter_upwards [hf,hs,hc,geo z] with x f h c near
  intro i
  letI : Nonempty S := ⟨i⟩
  let l := min x z
  let u := max x z
  let D := fun t => R M H t u - R M H t l
  obtain ⟨s,_,hm⟩ := Finset.exists_max_image Finset.univ D Finset.univ_nonempty
  apply le_trans (hm i (Finset.mem_univ _))
  by_contra! ht
  change ε < R M H s (max x z) - R M H s (min x z) at ht
  rcases near s with e | ⟨hz,keep | ⟨jump,link⟩⟩
  · have hc := abs_lt.mp (c s)
    have rx : R M H s x = factor x ((H s).L z) * R M H s ((H s).L z) := by
      rw [R_fixed M H sol s x,e]
    rcases le_total x z with le|le
    · rw [max_eq_right le,min_eq_left le,rx] at ht
      linarith
    · rw [max_eq_left le,min_eq_right le,rx] at ht
      linarith
  · have hu : (H s).L u = u := by rcases le_total x z with e|e <;> simp [u,e,hz,keep]
    have hl : (H s).L l = l := by rcases le_total x z with e|e <;> simp [l,e,hz,keep]
    have fl : flow M s u - flow M s l < (1-M.beta)*ε := by
      rcases le_total x z with e|e
      · unfold u l
        rw [max_eq_right e,min_eq_left e]
        linarith [(abs_lt.mp (f s)).1]
      · unfold u l
        rw [max_eq_left e,min_eq_right e]
        exact (abs_lt.mp (f s)).2
    have bound := Q_mono M s (v := D) (w := fun _ => D s) (fun t => hm t (Finset.mem_univ _))
    rw [Q_const] at bound
    have eq : D s = flow M s u - flow M s l + Q M s D := by
      change R M H s u - R M H s l = _
      rw [R_rec M H sol s u hu,R_rec M H sol s l hl]
      simp only [D,Q,mul_sub,Finset.sum_sub_distrib]
      ring
    have pos := mul_lt_mul_of_pos_left (show ε < D s from ht) (sub_pos.mpr M.beta_lt_one)
    linarith only [pos,eq,bound,fl]
  · rcases jump with ⟨lt,hx⟩ | ⟨lt,hx⟩
    · rw [max_eq_right lt.le,min_eq_left lt.le] at ht
      linarith only [ht,(abs_lt.mp (h s)).1,left_jump M H sol s x z hz hx link]
    · rw [max_eq_left lt.le,min_eq_right lt.le] at ht
      linarith only [he,ht,right_jump M H sol s x z hz hx lt.le link]

/-- Intermediate-value argument for a function with no upward jumps. -/
theorem crossing (f : ℝ → ℝ) (h : ∀ z ε, 0 < ε →
    ∀ᶠ x in 𝓝 z, f (max x z) - f (min x z) ≤ ε)
    {l u : ℝ} (lu : l ≤ u) (hl : f l ≤ 0) (hu : 0 ≤ f u) : ∃ z, f z = 0 := by
  let A := {x | l ≤ x ∧ 0 ≤ f x}
  have ne : A.Nonempty := ⟨u,lu,hu⟩
  have lb : l ∈ lowerBounds A := fun _ hx => hx.1
  let z := sInf A
  have lz : l ≤ z := le_csInf ne lb
  have zz (x : ℝ) (hx : x ∈ A) : z ≤ x := csInf_le ⟨l,lb⟩ hx
  refine ⟨z,le_antisymm ?_ ?_⟩
  · by_contra! hp
    have lz' : l < z := lt_of_le_of_ne lz fun h => (not_le.mpr hp) (h ▸ hl)
    obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp (h z (f z/2) (by linarith))
    obtain ⟨x,hx,hxz⟩ := exists_between (max_lt lz' (show z-δ < z by linarith))
    obtain ⟨lx,dx⟩ := max_lt_iff.mp hx
    have e := hδ (y := x) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [max_eq_right hxz.le,min_eq_left hxz.le] at e
    exact (not_le.mpr hxz) (zz x ⟨lx.le, by linarith⟩)
  · by_contra! hn
    obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp (h z (-f z/2) (by linarith))
    obtain ⟨x,hx,hxz⟩ := exists_lt_of_csInf_lt ne (show z < z+δ by linarith)
    have zx := zz x hx
    have e := hδ (y := x) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [max_eq_left zx,min_eq_right zx] at e
    linarith [hx.2]

theorem budget (sol : Consistent M H) (geo : Geometry (fun s => (H s).L)) (s : S) :
    ∃ x, R M H s x = 0 := by
  obtain ⟨l,u,hu⟩ := sol.bounded
  have hl := hu s (l-1)
  have hr := hu s (u+1)
  apply crossing _ _ (show l - 1 ≤ u + 1 by linarith [hl.1,hl.2])
  · rw [other M H sol,(H s).complementary₁ ((sub_one_lt _).trans_le hl.1),mul_zero]
    exact sub_nonpos.mpr (F_nn M H sol _ _ _)
  · rw [R,(H s).complementary₂ (hr.2.trans_lt (lt_add_one _)),sub_zero]
    exact F_nn M H sol _ _ _
  · intro z ε he
    exact (no_upward M H sol geo z he).mono fun x hx => hx s

end MarkovEquilibrium.Revision.Jump
