import MarkovEquilibrium.Revision.Central
/-! Checking the economic primitives of the induction problem in Appendix C.2. -/
noncomputable section
open Set Real Classical
namespace MarkovEquilibrium.Revision.Central
open TwoSharing.Economy
variable {S : Type*} [Fintype S]

lemma flow_up {m n x y e : ℝ} (hn : 0 < n) (hm : n < m) (h : x < y)
    (he : n * (y-e) ≤ 0) : m * (x-e) < n * (y-e) := by
  have hy : y-e ≤ 0 := le_of_not_gt (fun hp => (not_lt.mpr he) (mul_pos hn hp))
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (hn.trans hm)).trans_le
    (mul_le_mul_of_nonpos_right hm.le hy)

lemma flow_bound {x e t b g : ℝ} (ht : 0 < t) (hg : 0 < g) (he : 0 < e)
    (hx : 0 < x) (hb : x ≤ b) : t * x ^ (-g) * (x-e) ≤ t * e ^ (-g) * b := by
  have hp := mul_pos ht (rpow_pos_of_pos he (-g))
  rcases le_total x e with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos ht (rpow_pos_of_pos hx _)).le (sub_nonpos.mpr h)).trans
      (mul_nonneg hp.le (hx.le.trans hb))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos he h
    (neg_nonpos.mpr hg.le)) ht.le) (by linarith) (sub_nonneg.mpr h) hp.le

omit [Fintype S] in
theorem economic_good (d : TwoSharing.Economy S) (i : S) : Good (d.g₁ i) (d.g₂ i) := by
  let D := d.E i - (d.e₁ i + d.e₂ i)
  have hp : 0 < D := sub_pos.mpr (d.slack i)
  have j k : J (d.g₁ i) (d.g₂ i) k = d.m₁ i k * D := by
    rw [J,g₁,g₂,← mul_assoc,← d.m_ratio,← mul_add]
    unfold D
    congr 1
    linarith [d.clear i k]
  have h k : H (d.g₁ i) (d.g₂ i) k = d.m₂ i k * D := by
    rw [H_eq,j,d.m_ratio,← mul_assoc,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  have m₁' : StrictAnti (d.m₁ i) := fun _ _ hxy => mul_lt_mul_of_pos_left
    (rpow_lt_rpow_of_neg (d.pos₁ _ _) (d.strict_c i hxy) (neg_neg_of_pos d.hg₁)) (d.ht₁ _)
  have c₂' : StrictAnti (d.c₂ i) := fun _ _ hxy => sub_lt_sub_left (d.strict_c i hxy) _
  have m₂' : StrictMono (d.m₂ i) := fun _ _ hxy => mul_lt_mul_of_pos_left
    (rpow_lt_rpow_of_neg (d.pos₂ _ _) (c₂' hxy) (neg_neg_of_pos d.hg₂)) (d.ht₂ _)
  refine ⟨d.cont_g₁ i,d.cont_g₂ i,?_,?_,d.data.short₁ i,d.data.short₂ i,
    fun _ _ hxy => flow_up (d.mu₁ _ _) (m₁' hxy) (d.strict_c i hxy),
    fun _ _ hxy => flow_up (d.mu₂ _ _) (m₂' hxy) (c₂' hxy),?_,?_,?_⟩
  · exact ⟨_,fun k => flow_bound (d.ht₁ i) d.hg₁ (d.he₁ i) (d.pos₁ i k) (d.mem i k).2.le⟩
  · exact ⟨_,fun k => flow_bound (d.ht₂ i) d.hg₂ (d.he₂ i) (d.pos₂ i k)
      (show d.c₂ i k ≤ d.E i from sub_le_self _ (d.pos₁ i k).le)⟩
  · intro k
    rw [j]; exact mul_pos (d.mu₁ _ _) hp
  · intro x y hxy
    rw [j,j]; exact mul_lt_mul_of_pos_right (m₁' hxy) hp
  · intro x y hxy
    rw [h,h]; exact mul_lt_mul_of_pos_right (m₂' hxy) hp

def economy (d : TwoSharing.Economy S) (row : ∀ s, ∑ t, d.P s t = 1) : Problem S :=
  ⟨kernel d row,d.g₁,d.g₂,economic_good d⟩

end MarkovEquilibrium.Revision.Central
