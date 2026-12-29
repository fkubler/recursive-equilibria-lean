import MarkovEquilibrium.Revision.SharpNear
import MarkovEquilibrium.Revision.SharpSelection
import MarkovEquilibrium.Revision.SharpEffCalculus

/-! We eliminate the adjusting weights before comparing wealth. When A
does not adjust, the wealth of C is exactly Ceff. When C does not
adjust, the wealth of A is Aeff. This avoids asymptotic error bounds
for the size of adjustments. -/
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots
open Filter Set Topology
set_option maxHeartbeats 2400000

variable {γ ι y x A C : ℝ} {i : Bool} {q : Setup γ ι}

namespace Setup

def xa (q : Setup γ ι) (y : ℝ) := 1/g γ q.t y
def bar (q : Setup γ ι) := Abar γ q.d q.t q.K q.θ q.D
def ae (q : Setup γ ι) := Aeff γ q.d q.t q.K q.θ q.D
def effectiveC (q : Setup γ ι) := Ceff γ q.d q.t q.K q.θ q.D

lemma gp (hd : ψ γ y < q.Ω) : 0 < g γ q.t y := by
  rw [g,sub_pos,mul_comm,← lt_div_iff₀ q.tp]
  exact hd

lemma fg (hy : 0 < y) (he : residual γ q.d q.t q.K y = 0) :
    f γ q.d q.K y = g γ q.t y := by
  obtain ⟨hd,hf⟩ := (equation q.dp q.kp hy).mp he
  have hg : 0 < g γ q.t y := sub_pos.mpr hd
  rw [f,div_eq_iff q.kp.ne',mul_comm (g γ q.t y)]
  exact (div_eq_iff hg.ne').mp hf

lemma bar_root (hy : 0 < y) (he : residual γ q.d q.t q.K y = 0) :
    q.bar y = q.θ * (q.D-ψ γ y) := by
  rw [bar,Abar,fg hy he,sub_self,mul_zero,zero_div,add_zero]

lemma ae_root (hy : 0 < y) (he : residual γ q.d q.t q.K y = 0) :
    q.ae y = (q.xa y)^γ * (q.θ*(q.D-ψ γ y)) := by
  change (1/f γ q.d q.K y)^γ * q.bar y = _
  rw [bar_root hy he,fg hy he]; rfl

lemma ce_root (hy : 0 < y) (he : residual γ q.d q.t q.K y = 0) :
    q.effectiveC y = q.wc (q.xa y) y 1 := by
  have hg : 0 < g γ q.t y := sub_pos.mpr ((equation q.dp q.kp hy).mp he).1
  have hp : 0 < q.xa y := one_div_pos.mpr hg
  have ht := q.θp.ne'
  have hr : q.θ/(g γ q.t y-(1-q.θ)*g γ q.t y) = q.xa y := by
    rw [xa,show g γ q.t y-(1-q.θ)*g γ q.t y = q.θ*g γ q.t y by ring]
    field_simp
  have hx : q.xa y * g γ q.t y = 1 := one_div_mul_cancel hg.ne'
  rw [effectiveC,Ceff,fg hy he,hr,wc,Ω,← mul_power γ hp]
  linear_combination (1-q.θ)/q.t * (q.xa y)^(γ-1) * hx


lemma res_fact (hy : 0 < y) :
    residual γ q.d q.t q.K y = (f γ q.d q.K y - g γ q.t y) * q.K * (1+y^(γ-1)) := by
  have hp := (add_pos one_pos (Real.rpow_pos_of_pos hy (γ-1))).ne'
  have hk := q.kp.ne'
  rw [form hy,f,g,ψ,φ]
  field_simp
  <;> ring

lemma wc_mono {x' y' : ℝ} (hx : 0 < x) (hy : 0 < y) (hxx : x ≤ x') (hyy : y ≤ y')
    (hc : 1 ≤ C) : q.wc x y 1 ≤ q.wc x' y' C := by
  have hg := q.risk
  have hψ : ψ γ y ≤ ψ γ y' := hyy.eq_or_lt.elim (fun h => by rw [h])
    (fun h => (psi_inc hg hy h).le)
  unfold wc
  apply add_le_add
  · exact mul_le_mul (Real.rpow_le_rpow hx.le hxx (by linarith))
      (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le hyy (by linarith)) q.dp.le) hψ)
      (add_nonneg (mul_nonneg q.dp.le (Real.rpow_nonneg hy.le _)) (psi_p hy).le)
      (Real.rpow_nonneg (hx.le.trans hxx) _)
  · have hp := mul_pos q.theta q.pos
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc hp.le)
      (Real.rpow_le_rpow hx.le hxx (by linarith)) (Real.rpow_nonneg hx.le _)
      (mul_nonneg hp.le (zero_le_one.trans hc))
end Setup

namespace Reduced
variable (r : Reduced q i x y A C)
include r

lemma factor : 1 ≤ q.θ*A+(1-q.θ)*C := by
  linarith only [mul_le_mul_of_nonneg_left r.a q.θp.le,mul_le_mul_of_nonneg_left r.c q.theta.le]

lemma xg : x * g γ q.t y = q.θ*A+(1-q.θ)*C := by
  rw [r.eq92, g]
  have h : 0 < 1-q.t*ψ γ y := Setup.gp r.domain
  field_simp

lemma xf : x * f γ q.d q.K y = C := by
  have h : 0 < q.θ*A+(1-q.θ)*C := one_pos.trans_le r.factor
  have hK := q.kp.ne'
  have he := r.eq93
  change y*(1+q.d-φ γ y)/g γ q.t y = _ at he
  rw [← r.xg,div_eq_div_iff (Setup.gp r.domain).ne' (mul_pos r.xp (Setup.gp r.domain)).ne'] at he
  apply mul_right_cancel₀ (Setup.gp r.domain).ne'
  rw [f]
  field_simp
  <;> linear_combination he

lemma x_ge : q.xa y ≤ x := by
  rw [Setup.xa,div_le_iff₀ (Setup.gp r.domain),r.xg]
  exact r.factor


lemma key :
    x * residual γ q.d q.t q.K y = (C-A) * (q.θ*q.K*(1+y^(γ-1))) := by
  rw [Setup.res_fact r.yp,← mul_assoc x,← mul_assoc x,mul_sub,r.xf,r.xg]
  ring

lemma compare : residual γ q.d q.t q.K y ≤ 0 ↔ C ≤ A := by
  have h := mul_pos (mul_pos q.θp q.kp) (add_pos one_pos (Real.rpow_pos_of_pos r.yp (γ-1)))
  constructor
  · intro he
    by_contra! ht
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos r.xp.le he))
      (r.key.symm ▸ mul_pos (sub_pos.mpr ht) h : 0 < x * residual γ q.d q.t q.K y)
  · intro he
    by_contra! ht
    linarith only [r.key,mul_pos r.xp ht,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) h.le]

lemma sign : residual γ q.d q.t q.K y < 0 ↔ C < A := by
  have h := mul_pos (mul_pos q.θp q.kp) (add_pos one_pos (Real.rpow_pos_of_pos r.yp (γ-1)))
  constructor
  · intro he
    by_contra! ht
    linarith only [r.key,mul_neg_of_pos_of_neg r.xp he,mul_nonneg (sub_nonneg.mpr ht) h.le]
  · intro he
    by_contra! ht
    linarith only [r.key,mul_nonneg r.xp.le ht,mul_neg_of_neg_of_pos (sub_neg.mpr he) h]

lemma wa_eq : q.wa x y C = x^γ * q.bar y := by
  rw [Setup.wa,Setup.bar,Abar,← r.xf,Setup.Ω,g]
  have h := r.xp.ne'
  have ht := q.tp.ne'
  congr 1
  field_simp
  <;> ring

lemma wa_ae (hc : C = 1) : q.wa x y C = q.ae y := by
  have hf := r.xf.trans hc
  have h : x = 1/f γ q.d q.K y := (eq_div_iff (right_ne_zero_of_mul_eq_one hf)).mpr hf
  rw [r.wa_eq,h]
  rfl

lemma wc_ce (ha : A = 1) : q.wc x y C = q.effectiveC y := by
  have he : x * (g γ q.t y - (1-q.θ)*f γ q.d q.K y) = q.θ := by
    rw [mul_sub,mul_left_comm x (1-q.θ),r.xf,r.xg,ha]
    ring
  have hx : q.θ / (g γ q.t y - (1-q.θ)*f γ q.d q.K y) = x :=
    (div_eq_iff (right_ne_zero_of_mul (he.trans_ne q.θp.ne'))).mpr he.symm
  rw [Setup.effectiveC,Ceff,hx,Setup.wc,← r.xf,← mul_power γ r.xp,Setup.Ω]
  ring
end Reduced

end MarkovEquilibrium.Revision.ThreeRoots
