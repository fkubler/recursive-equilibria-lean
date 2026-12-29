import MarkovEquilibrium.Revision.SharpEffCalculus

/-! Sign calculations at the cusp and the open conditions that suffice
for monotonicity of each of the two effective wealths. -/
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots
open Filter Set Topology Eff
set_option maxHeartbeats 3500000
variable {γ ι d t K θ D y : ℝ}

lemma Cusp.contact (q : Cusp γ ι) :
    f γ q.d q.K q.c = g γ q.t q.c ∧ fp γ q.d q.K q.c = gp γ q.t q.c := by
  let r := fun x => q.K * ((f γ q.d q.K x - g γ q.t x)*(1+x^(γ-1)))
  have eq (x : ℝ) (hx : 0 < x) : residual γ q.d q.t q.K x = r x := by
    have h := Real.rpow_pos_of_pos hx (γ-1)
    have hk := q.kp.ne'
    rw [form hx]
    unfold r f g ψ φ
    field_simp
    <;> ring
  have nc := (show 0 < 1+q.c^(γ-1) from add_pos one_pos (Real.rpow_pos_of_pos q.cp _)).ne'
  have hc : f γ q.d q.K q.c = g γ q.t q.c := by
    have e : r q.c = 0 := (eq _ q.cp).symm.trans q.zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left q.kp.ne')).resolve_right nc)
  have h := (((df γ q.d q.K q.cp).sub (dg γ q.t q.cp)).mul
    (((hasDerivAt_id' q.c).rpow_const (p := γ-1) (Or.inl q.cp.ne')).const_add 1)).const_mul q.K
  have same : residual γ q.d q.t q.K =ᶠ[𝓝 q.c] r := by
    filter_upwards [lt_mem_nhds q.cp] with x hx using eq x hx
  have he := (h.congr_of_eventuallyEq same).unique (derivative γ q.d q.t q.K q.cp)
  rw [q.flat,hc,sub_self,zero_mul,add_zero] at he
  exact ⟨hc,sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left q.kp.ne')).resolve_right nc)⟩

namespace Eff

def ap (γ d t K θ y : ℝ) :=
  θ*(-ps γ y)+(1-θ)*(gp γ t y-fp γ d K y)/t
def z (γ d t K θ y : ℝ) := g γ t y-(1-θ)*f γ d K y
def zp (γ d t K θ y : ℝ) := gp γ t y-(1-θ)*fp γ d K y
def m (γ d t K θ y : ℝ) := d*y^γ+ψ γ y+(1-θ)/t*f γ d K y
def mp (γ d t K θ y : ℝ) := d*(γ*y^(γ-1))+ps γ y+(1-θ)/t*fp γ d K y
def aTest (γ d t K θ D y : ℝ) :=
  f γ d K y * ap γ d t K θ y - γ * fp γ d K y * Abar γ d t K θ D y
def cTest (γ d t K θ y : ℝ) :=
  z γ d t K θ y * mp γ d t K θ y - γ * zp γ d t K θ y * m γ d t K θ y

lemma da (γ d t K θ D : ℝ) (hy : 0 < y) :
    HasDerivAt (Abar γ d t K θ D) (ap γ d t K θ y) y :=
  (((dψ γ hy).const_sub D).const_mul θ).add
    ((((dg γ t hy).sub (df γ d K hy)).const_mul (1-θ)).div_const t)

lemma dz (γ d t K θ : ℝ) (hy : 0 < y) :
    HasDerivAt (z γ d t K θ) (zp γ d t K θ y) y :=
  (dg γ t hy).sub ((df γ d K hy).const_mul (1-θ))

lemma dm (γ d t K θ : ℝ) (hy : 0 < y) :
    HasDerivAt (m γ d t K θ) (mp γ d t K θ y) y := by
  simpa only [one_mul] using (((((hasDerivAt_id' y).rpow_const (p := γ)
    (Or.inl hy.ne')).const_mul d).add (dψ γ hy)).add ((df γ d K hy).const_mul ((1-θ)/t)))

def Signs (γ d t K θ D y : ℝ) : Prop :=
  0 < y ∧ 0 < f γ d K y ∧ 0 < z γ d t K θ y ∧ 0 < Abar γ d t K θ D y ∧
  aTest γ d t K θ D y < 0 ∧ 0 < cTest γ d t K θ y

lemma center (q : Cusp γ ι) (hθ : 0 < θ) (h₁ : θ < 1) :
    Signs γ q.d q.t q.K θ q.c q.c := by
  obtain ⟨e,e'⟩ := q.contact
  have hp := (equation q.dp q.kp q.cp).mp q.zero
  have posg : 0 < g γ q.t q.c := sub_pos.mpr hp.1
  have posf := e.symm ▸ posg
  have hz : z γ q.d q.t q.K θ q.c = θ * g γ q.t q.c := by
    rw [z,e]; ring
  have hn : zp γ q.d q.t q.K θ q.c = θ * gp γ q.t q.c := by
    rw [zp,e']; ring
  have hpz : 0 < z γ q.d q.t q.K θ q.c := (mul_pos hθ posg).trans_eq hz.symm
  have hpg := ps_pos q.risk q.cp
  have ha : Abar γ q.d q.t q.K θ q.c q.c = θ*(q.c-ψ γ q.c) := by
    rw [Abar,e,sub_self,mul_zero,zero_div,add_zero]
  have hd : ap γ q.d q.t q.K θ q.c = θ*(-ps γ q.c) := by
    rw [ap,e',sub_self,mul_zero,zero_div,add_zero]
  have cg : γ*q.t*q.c < 1 := by linarith only [q.small]
  have hy := (psi_bounds γ q.cp)
  refine ⟨q.cp,posf,hpz,(mul_pos hθ (sub_pos.mpr hy.2)).trans_eq ha.symm,?_,?_⟩
  · rw [aTest,ha,hd,e,e',g,gp]
    have hh := W_sign q.risk q.tp hθ cg hy.1.le
    linarith only [mul_neg_of_pos_of_neg hpg hh]
  · have hg : 0 < γ := by linarith [q.risk]
    have hm : 0 < m γ q.d q.t q.K θ q.c :=
      add_pos (add_pos (mul_pos q.dp (Real.rpow_pos_of_pos q.cp _)) hy.1)
        (mul_pos (div_pos (sub_pos.mpr h₁) q.tp) posf)
    have ht : (1-θ)/q.t * gp γ q.t q.c = -(1-θ)*ps γ q.c := by
      have ht := q.tp.ne'
      rw [gp]
      field_simp
      <;> ring
    have hm' : 0 < mp γ q.d q.t q.K θ q.c := by
      rw [mp,e',ht]
      linarith only [mul_pos q.dp (mul_pos hg (Real.rpow_pos_of_pos q.cp (γ-1))),mul_pos hθ hpg]
    have hs : zp γ q.d q.t q.K θ q.c < 0 := by
      rw [hn,gp]; exact mul_neg_of_pos_of_neg hθ (mul_neg_of_neg_of_pos (neg_neg_of_pos q.tp) hpg)
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hg hs) hm).trans
      (mul_pos hpz hm'))

end Eff
end MarkovEquilibrium.Revision.ThreeRoots
