import MarkovEquilibrium.Revision.SharpMarket
/-! Branch clearing at positive ε and ε = 0 in price and weight roots. -/
noncomputable section
open Set Real Classical Filter
open scoped Topology
namespace MarkovEquilibrium.Revision.ThreeRoots.Setup
open Model Branch FinitePrimitives
set_option maxHeartbeats 2200000
variable {γ ι : ℝ} (q : Setup γ ι)

def cons (η ε : ℝ) (i : Bool) (x : Triple) (z : Plan) (h t : I) :=
  q.R η ε i h t*z h t/x t

def wealth (η ε : ℝ) (i : Bool) (x : Triple) (z : Plan) (h t : I) :=
  ∑ j, if t ≤ j then x j ^ γ * (q.cons η ε i x z h j - q.e ε i h j) else 0

def prev (z : Plan) (h t : I) := if t = 0 then 1 else z h (chain.parent t)

structure Solution (η ε : ℝ) (i : Bool) (x : Triple) (z : Plan) : Prop where
  xp : ∀ t, 0 < x t
  zp : ∀ h t, 1 ≤ z h t
  mono : ∀ h t, prev z h t ≤ z h t
  floor : ∀ h t, 0 ≤ q.wealth η ε i x z h t
  bind : ∀ h t, (z h t - prev z h t) * q.wealth η ε i x z h t = 0
  clear : ∀ t, ∑ h, q.cons η ε i x z h t = q.resources ε i t

def prices (γ : ℝ) (x : Triple) := fun t => x t ^ γ
def priceRoot (γ : ℝ) (p : Triple) := fun t => p t ^ (1/γ)
def rootZ (γ : ℝ) (A : FiniteEconomy I I) (ν : Plan) (h t : I) :=
  (effectiveQ A ν h t) ^ (-(1/γ))

variable {η ε : ℝ} {i : Bool} {x : Triple} {z : Plan}

lemma recovered (γ : ℝ) (hg : 0 < γ) {u : ℝ} (hu : 0 < u) :
    (u ^ (1/γ)) ^ γ = u := by
  rw [← Real.rpow_mul hu.le,one_div,inv_mul_cancel₀ hg.ne',Real.rpow_one]

include q in
lemma solve {a u v r : ℝ} (ha : 0 < a) (hu : 0 < u) (hv : 0 < v) (hr : 0 < r)
    (eq : a^γ * u^(-γ) = v * r) :
    u = a * r ^ (-(1/γ)) / v ^ (1/γ) := by
  have gr := q.risk_pos
  have ht : (a/u)^γ = v*r := by rw [div_rpow ha.le hu.le,div_eq_mul_inv,← rpow_neg hu.le,eq]
  have h := congrArg (fun y : ℝ => y ^ (1/γ)) ht
  dsimp only at h
  rw [← rpow_mul (div_pos ha hu).le,mul_one_div_cancel gr.ne',rpow_one,
    mul_rpow hv.le hr.le] at h
  rw [rpow_neg hr.le]
  have hp := rpow_pos_of_pos hv (1/γ)
  have hp' := rpow_pos_of_pos hr (1/γ)
  field_simp
  rw [(div_eq_iff hu.ne').mp h]
  ring

theorem decode (hη : 0 < η) (hε : 0 < ε) {p : Triple} {c ν : Plan}
    (hk : FiniteKKT (q.M hη hε i) p c ν) (hc : IsFiniteClearing (q.M hη hε i) p c) :
    let x := priceRoot γ p
    let z := rootZ γ (q.M hη hε i) ν
    q.Solution η ε i x z ∧ (∀ t, p t = x t ^ γ) ∧ c = q.cons η ε i x z ∧
      (∀ h t, 0 < ν h t ↔ prev z h t < z h t) ∧
      (∀ h t, finiteWealth (q.M hη hε i) h p (c h) t = q.wealth η ε i x z h t) := by
  let N := q.M hη hε i
  let X := priceRoot γ p
  let Z := rootZ γ N ν
  let r := effectiveQ N ν
  obtain ⟨hp,hc',hf,hn,hr,hst,hb⟩ := hk
  have po (t : I) : p t = X t ^ γ := (recovered γ q.risk_pos (hp t)).symm
  have ceq : c = q.cons η ε i X Z := by
    funext h t
    have hs := hst h t
    rw [q.a_eq hη hε] at hs
    exact q.solve (q.R_pos hη hε i h t) (hc' _ _) (hp t) (hr h t) hs
  have weq (h t : I) : finiteWealth N h p (c h) t = q.wealth η ε i X Z h t := by
    unfold finiteWealth wealth
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show N.tree.Ancestor t j ↔ t ≤ j from Branch.ancestor t j,
      show N.floor h j = q.e ε i h j from q.floor_eq hη hε i h j,po j,ceq]
    split_ifs <;> rfl
  have hprev (h t : I) : prev Z h t = (r h t + ν h t)^(-(1/γ)) := by
    by_cases ht : t = 0
    · subst t
      have eq : r h 0 = 1-ν h 0 := effectiveQ_root N ν h
      rw [eq,sub_add_cancel,one_rpow,prev,if_pos rfl]
    · have eq : r h t = r h (chain.parent t) - ν h t :=
        effectiveQ_edge N ν h t (show t ≠ 0 from ht)
      rw [eq,sub_add_cancel,prev,if_neg ht]
      rfl
  have neg := neg_neg_of_pos (one_div_pos.mpr q.risk_pos)
  have eq (h t : I) : 0 < ν h t ↔ prev Z h t < Z h t := by
    rw [hprev]
    constructor
    · exact fun e => rpow_lt_rpow_of_neg (hr h t) (lt_add_of_pos_right _ e) neg
    · intro h'
      exact (hn h t).lt_of_ne fun e => by
        rw [← e,add_zero] at h'
        exact lt_irrefl _ h'
  have mz (h t : I) : prev Z h t ≤ Z h t := by
    rw [hprev]
    exact rpow_le_rpow_of_nonpos (hr h t) (le_add_of_nonneg_right (hn h t)) neg.le
  refine ⟨⟨fun t => rpow_pos_of_pos (hp t) _,?_,mz,?_,?_,?_⟩,po,ceq,eq,weq⟩
  · intro h t
    have h0 : 1 ≤ Z h 0 := mz h 0
    have h1 : Z h 0 ≤ Z h 1 := mz h 1
    have h2 : Z h 1 ≤ Z h 2 := mz h 2
    fin_cases t
    · exact h0
    · exact h0.trans h1
    · exact h0.trans (h1.trans h2)
  · intro h t
    exact ((hf h).2 t).trans_eq (weq h t)
  · intro h t
    change (Z h t - prev Z h t) * q.wealth η ε i X Z h t = 0
    rcases (mz h t).eq_or_lt with e|e
    · rw [e.symm,sub_self,zero_mul]
    have hv := (mul_eq_zero.mp (hb h t)).resolve_left ((eq h t).mpr e).ne'
    rw [← weq h t,hv,mul_zero]
  · intro t
    rw [← ceq]
    exact (hc.2.2 t).trans (q.resources_eq hη hε i t)

end MarkovEquilibrium.Revision.ThreeRoots.Setup
