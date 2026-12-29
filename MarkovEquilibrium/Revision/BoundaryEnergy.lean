import MarkovEquilibrium.Revision.BoundaryDifferential

/-! The finite branch decomposition and scalar comparison. -/

noncomputable section
open scoped BigOperators Topology
open Set Finset Filter
attribute [local instance] Classical.propDecidable
namespace MarkovEquilibrium.Revision.Boundary
open FinitePrimitives Model
variable {H N : Type*} [Fintype H] [Fintype N]

def loss (q ε ω E : ℝ) := (1-(2*q-1)^2)*ω - (1-ε)*E

theorem deriv_household (M : FiniteEconomy H N) (b : ConsistentBranch M)
    (h : H) (P : ℝ → PriceDomain N) (u v : N → ℝ) (t q ε K : ℝ)
    (hP : ∀ i, HasDerivAt (fun s => (P s).val i) ((P t).val i * v i) t)
    (hu : ∀ i, u i = q * (P t).val i ^ q * v i)
    (hq : 0 ≤ q) (hσ : 1-q ≤ 1/M.gamma h)
    (hK : 0 ≤ K) (hε : ε ≤ 1)
    (hcase : ε = 0 ∨ ε = gain q K ∧
      ∀ i, branchDemand M b.val (P t) h i ≤ K * M.floor h i) :
    Upper (fun s => ∑ i, u i * ((P s).val i ^ (1-q) * branchDemand M b.val (P s) h i)) t
      (∑ i, (1-ε)/4 * ((P t).val i * M.floor h i * (v i)^2)) := by
  let f := fun i s => u i * ((P s).val i ^ (1-q) * branchDemand M b.val (P s) h i)
  let R := fun i => (1-ε)/4 * ((P t).val i * M.floor h i * (v i)^2)
  let S := fun B => Finset.univ.filter (fun i => branchBlock M b.val h i = B)
  have hf : (fun s => ∑ i, f i s) = (fun s => ∑ B : Finset N, ∑ i ∈ S B, f i s) :=
    funext fun _ => (sum_by_branchBlock M b.val h _).symm
  change Upper (fun s => ∑ i, f i s) t (∑ i, R i)
  rw [hf,← sum_by_branchBlock M b.val h R]
  apply upper_sum Finset.univ (fun B s => ∑ i ∈ S B, f i s) t (fun B => ∑ i ∈ S B, R i)
  intro B _
  by_cases hne : (S B).Nonempty
  · obtain ⟨n, hn⟩ := hne
    have hnb : branchBlock M b.val h n = B := (Finset.mem_filter.mp hn).2
    by_cases hB : B = ∅
    · rw [hB]
      apply upper_sum _ f t R
      intro k hk
      have hkf : branchBlock M b.val h k = ∅ := (Finset.mem_filter.mp hk).2
      simp only [f, branchDemand_free M b.val h k hkf]
      exact deriv_free (hP k) ((P t).property k) (hu k) hq hσ
        (M.a_pos h k) (M.mu_pos h) (M.floor_nonneg h k) hε
    · have hfeq : S B = B := branchBlock_fiber M b h B hB n hnb
      rw [hfeq]
      let a := fun i : B => (M.a h i.val) ^ (1/M.gamma h)
      let e := fun i : B => M.floor h i.val
      let p := fun s (i : B) => (P s).val i.val
      have hepos : ∃ i : B, 0 < e i := by
        obtain ⟨k, hk, he⟩ := branchBlock_positive_floor M b.val h n B hB hnb
        exact ⟨⟨k,hk⟩, he⟩
      have he (s : ℝ) (k : B) :
          CES.demand (1/M.gamma h) a e (p s) k = branchDemand M b.val (P s) h k.val := by
        have hk : branchBlock M b.val h k.val = B :=
          (b.property h n k.val (hnb ▸ k.property)).trans hnb
        rw [branchDemand_bound M b.val h k.val B hB hk]
        exact ces_subtype_eq M h B (P s).val k
      have hc : ε = 0 ∨ ε = gain q K ∧
          ∀ i, CES.demand (1/M.gamma h) a e (p t) i ≤ K * e i := by
        rcases hcase with h0 | ⟨h₁,h₂⟩
        · exact Or.inl h0
        exact Or.inr ⟨h₁, fun i => (he t i).trans_le (h₂ i.val)⟩
      have had := deriv_block p a e (fun i => u i.val) (fun i => v i.val) t q
        (1/M.gamma h) ε K (fun i => hP i.val) (fun i => (P t).property i.val)
        (fun i => hu i.val) hq hσ (fun i => Real.rpow_pos_of_pos (M.a_pos h i.val) _)
        (fun i => M.floor_nonneg h i.val) hepos hK hc
      simp_rw [he] at had
      have hs : (fun s => ∑ i ∈ B, f i s) = (fun s => ∑ i : B, f i.val s) := by
        funext s
        exact (Finset.sum_coe_sort B (fun i => f i s)).symm
      rw [hs,← Finset.sum_coe_sort B R]
      exact had
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.sum_empty]
    exact ⟨0,hasDerivAt_const _ _,le_rfl⟩

/-- The correction uses the tangent inequality 2 D y' - D² ≤ (y')²
for y = √p. Its endpoint difference is exactly the desired square. -/
def correction (q ε ω E u D p s : ℝ) :=
  loss q ε ω E * (2*D*Real.sqrt p - D^2*s) - u * (p^(1-q) * ω)

theorem deriv_correction {P : ℝ → ℝ} {t v u q ε ω E D : ℝ}
    (hP : HasDerivAt P (P t * v) t) (hp : 0 < P t)
    (hu : u = q * P t ^ q * v) (hρ : 0 ≤ loss q ε ω E) :
    Upper (fun s => correction q ε ω E u D (P s) s) t
      (-((1-ε)/4 * (P t * E * v^2))) := by
  have hs : HasDerivAt (fun s => Real.sqrt (P s)) (Real.sqrt (P t) * (1/2*v)) t := by
    simpa only [Real.sqrt_eq_rpow] using deriv_pow hP hp (1/2)
  have hc : HasDerivAt (fun _ => ω) (ω * 0) t := by
    rw [mul_zero]
    exact hasDerivAt_const _ _
  have hd := (((hs.const_mul (2*D)).sub ((hasDerivAt_id' t).const_mul (D^2))).const_mul
    (loss q ε ω E)).sub (deriv_product hP hp hu hc)
  refine ⟨_,hd,?_⟩
  have hsq := mul_nonneg hρ (sq_nonneg (Real.sqrt (P t) * (1/2*v) - D))
  have hreplace : (Real.sqrt (P t) * (1/2*v) - D)^2 =
      P t * v^2 / 4 - D * Real.sqrt (P t) * v + D^2 := by
    rw [sub_sq,mul_pow,Real.sq_sqrt hp.le]
    ring
  rw [hreplace] at hsq
  unfold loss at hsq ⊢
  linarith only [hsq]

def objective (M : FiniteEconomy H N) (P : ℝ → PriceDomain N)
    (u D : N → ℝ) (q ε : ℝ) (c : PriceDomain N → H → N → ℝ) (s : ℝ) :=
  (∑ h, ∑ i, u i * ((P s).val i ^ (1-q) * c (P s) h i)) +
    ∑ i, correction q ε (M.resources i) (∑ h, M.floor h i) (u i) (D i) ((P s).val i) s

theorem deriv_objective (M : FiniteEconomy H N) (b : ConsistentBranch M)
    (P : ℝ → PriceDomain N) (u D v : N → ℝ) (t q ε K : ℝ)
    (hP : ∀ i, HasDerivAt (fun s => (P s).val i) ((P t).val i * v i) t)
    (hu : ∀ i, u i = q * (P t).val i ^ q * v i)
    (hq : 0 ≤ q) (hσ : ∀ h, 1-q ≤ 1/M.gamma h)
    (hK : 0 ≤ K) (hε : ε ≤ 1)
    (hρ : ∀ i, 0 ≤ loss q ε (M.resources i) (∑ h, M.floor h i))
    (hcase : ε = 0 ∨ ε = gain q K ∧
      ∀ h i, branchDemand M b.val (P t) h i ≤ K * M.floor h i) :
    Upper (objective M P u D q ε (branchDemand M b.val)) t 0 := by
  let f := fun h s => ∑ i, u i * ((P s).val i ^ (1-q) * branchDemand M b.val (P s) h i)
  let R := fun h i => (1-ε)/4 * ((P t).val i * M.floor h i * (v i)^2)
  let g := fun i s => correction q ε (M.resources i) (∑ h, M.floor h i)
    (u i) (D i) ((P s).val i) s
  let S := fun i => (1-ε)/4 * ((P t).val i * (∑ h, M.floor h i) * (v i)^2)
  have hf : ∀ h ∈ Finset.univ, Upper (f h) t (∑ i, R h i) := by
    intro h _
    apply deriv_household M b h P u v t q ε K hP hu hq (hσ h) hK hε
    exact hcase.imp_right (fun h' => ⟨h'.1,h'.2 h⟩)
  obtain ⟨d,hd,hd'⟩ := upper_sum Finset.univ f t (fun h => ∑ i, R h i) hf
  obtain ⟨e,he,he'⟩ := upper_sum Finset.univ g t (fun i => -(S i))
    (fun i _ => deriv_correction (hP i) ((P t).property i) (hu i) (hρ i))
  refine ⟨_,hd.add he,?_⟩
  have heq : (∑ h, ∑ i, R h i) = ∑ i, S i := by
    rw [Finset.sum_comm]
    simp only [R,S,Finset.mul_sum,Finset.sum_mul]
  rw [heq] at hd'
  rw [Finset.sum_neg_distrib] at he'
  linarith

end MarkovEquilibrium.Revision.Boundary
