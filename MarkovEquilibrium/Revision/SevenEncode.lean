import MarkovEquilibrium.Revision.SevenPolicy
import MarkovEquilibrium.Revision.OneWealth
import MarkovEquilibrium.Revision.MixedSupport

/-! From any initial shock and division to the recursion of Appendix B.3. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven
open Model TreeProbability Regularity Impatient OneDirection Set Classical
open Mixed (weights)
set_option maxHeartbeats 1600000
variable {J : Type*} [Countable J]
variable {M : Economy Bool Shock} {T : EventTree M J} {z : AllocationPrices Bool J}

/-- Division of the pledgeable endowment is unrestricted. -/
structure Matches (M : Economy Bool Shock) : Prop where
  beta : M.beta = 9/10
  gamma : M.gamma = fun _ => 3
  taste : M.taste = fun i s => if i then κ s else κ s * u s ^ 3
  floor_eq : M.floor = fun i s => floor v₀ s i
  unit : ∀ s, M.resources s = 1
  trans : M.transition = P

lemma base_matches : Matches (economy v₀ base.feasible) :=
  ⟨rfl,rfl,rfl,rfl,unit_resources base.feasible,rfl⟩

def ratioAt (T : EventTree M J) (z : AllocationPrices Bool J) (n : J) :=
  z.consumption false n / z.consumption true n / u (T.shock n)

namespace Matches
variable (h : Matches M) (hz : CompetitiveEquilibrium M T z)
include hz
lemma rp (n : J) : 0 < ratioAt T z n :=
  div_pos (div_pos (ce_consumption_pos M T hz _ _) (ce_consumption_pos M T hz _ _)) (u_pos _)

include h
lemma realize (n : J) (i : Bool) :
    z.consumption i n = C (T.shock n) (ratioAt T z n) i := by
  have hc := hz.2.2.1 n
  rw [h.unit,Fintype.sum_bool] at hc
  have hu := u_pos (T.shock n)
  have ht := ce_consumption_pos M T hz true n
  have hf := ce_consumption_pos M T hz false n
  have hx : u (T.shock n) * ratioAt T z n = z.consumption false n / z.consumption true n :=
    mul_div_cancel₀ _ hu.ne'
  have hh : 1 + u (T.shock n) * ratioAt T z n = 1 / z.consumption true n := by
    rw [hx]; field_simp; linarith
  cases i <;> simp only [C,if_true,if_false,Bool.false_eq_true,hh,hx] <;> field_simp <;> linarith

lemma mu (n : J) (i : Bool) :
    M.taste i (T.shock n) * (z.consumption i n) ^ (-M.gamma i) =
      m (T.shock n) (ratioAt T z n) / (if i then 1 else ratioAt T z n ^ 3) := by
  rw [h.taste,h.gamma,h.realize hz]
  exact static base.feasible _ (rp hz n) _


lemma weight_eq (n : J) : nodeWeights M T z n = weights (ratioAt T z n) := by
  let scale := discountProbability M T n * m (T.shock n) (ratioAt T z n) / z.price n
  have ha : 0 < scale := div_pos (mul_pos (discountProbability_pos _ _ _) (m_pos _ (rp hz _))) (hz.1 _)
  have he : nodeQ M T z n = fun i => scale * (if i then (1:ℝ) else ratioAt T z n ^ 3)⁻¹ := by
    funext i
    rw [nodeQ,utilityWeight,Real.rpow_eq_pow,mul_assoc,h.mu hz]
    unfold scale
    simp only [div_eq_mul_inv]
    ring
  rw [nodeWeights,he,Restriction.normalizedInverse_scale _ ha.ne']
  rfl

omit h hz in
lemma rises {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    weights x false < weights y false ∧ weights y true < weights x true := by
  have h := pow_lt_pow_left₀ hy hx.le (by decide : 3 ≠ 0)
  have hp := hx.trans hy
  simp only [weights,normalizedInverse,inv_inv,if_true,if_false,
    Bool.false_eq_true,Fintype.sum_bool]
  constructor <;> rw [div_lt_div_iff₀ (by positivity) (by positivity)] <;> nlinarith

def nextRatio (T : EventTree M J) (z : AllocationPrices Bool J) (s : Shock) (x : ℝ) : ℝ :=
  if he : ∃ n, T.shock n = s ∧ ratioAt T z (T.parent n) = x then ratioAt T z he.choose else 0

def val (T : EventTree M J) (z : AllocationPrices Bool J) (i : Bool) (s : Shock) (x : ℝ) : ℝ :=
  if he : ∃ n, T.shock n = s ∧ ratioAt T z n = x then Z M T z i he.choose else 0


variable (hm : Consistent M T z)
include hm

lemma next_eq (n : J) : nextRatio T z (T.shock n) (ratioAt T z (T.parent n)) = ratioAt T z n := by
  have he : ∃ j, T.shock j = T.shock n ∧ ratioAt T z (T.parent j) =
      ratioAt T z (T.parent n) := ⟨n,rfl,rfl⟩
  rw [nextRatio,dif_pos he]
  have hs : reducedState M T z he.choose = reducedState M T z n := by
    rw [reducedState,reducedState,h.weight_eq hz,h.weight_eq hz,he.choose_spec.1,he.choose_spec.2]
  unfold ratioAt
  rw [hm _ _ hs false,hm _ _ hs true,he.choose_spec.1]

lemma val_eq (n : J) (i : Bool) : val T z i (T.shock n) (ratioAt T z n) = Z M T z i n := by
  have he : ∃ j, T.shock j = T.shock n ∧ ratioAt T z j = ratioAt T z n := ⟨n,rfl,rfl⟩
  rw [val,dif_pos he]
  exact wealth_eq hz hm i he.choose_spec.1
    (by rw [h.weight_eq hz,h.weight_eq hz,he.choose_spec.2])


lemma value_recur (n : J) (i : Bool) :
    val T z i (T.shock n) (ratioAt T z n) =
      (if i then B (T.shock n) (ratioAt T z n) else A (T.shock n) (ratioAt T z n) v₀) +
      9/10 * ∑ t, P (T.shock n) t * val T z i t (nextRatio T z t (ratioAt T z n)) := by
  rw [h.val_eq hz hm,Z_split (Restriction.ce_innerConfiguration M T hz),
    future_eq hz i n (fun t => val T z i t (nextRatio T z t (ratioAt T z n))) (by
      intro j hj
      have he := h.next_eq hz hm j
      rw [((T.child_iff _ _).mp hj).2] at he
      dsimp only; rw [he,h.val_eq hz hm])]
  congr 1
  · unfold PrimitiveBounds.flow PrimitiveBounds.rawFlow
    rw [Real.rpow_eq_pow,← mul_assoc,h.mu hz,h.realize hz,h.floor_eq]
    cases i
    · rfl
    simp only [if_true,div_one,B]
    rw [show floor v₀ (T.shock n) true = floor 0 (T.shock n) true by cases T.shock n <;> rfl]
  · simp only [avg,h.trans,h.beta]

lemma get_child (n : J) {t : Shock} (ht : 0 < P (T.shock n) t) :
    ∃ j, T.parent j = n ∧ T.shock j = t ∧ nextRatio T z t (ratioAt T z n) = ratioAt T z j := by
  obtain ⟨j,⟨hj,hs⟩,_⟩ := T.successor n t (by rwa [h.trans])
  have hp := ((T.child_iff _ _).mp hj).2
  exact ⟨j,hp,hs,by rw [← hs,← hp,h.next_eq hz hm]⟩


theorem policy : Nonempty Policy := by
  let K (i : Bool) := PrimitiveBounds.surplusCap M i / (1-M.beta)
  have hi := Restriction.ce_innerConfiguration M T hz
  refine ⟨⟨fun s => {x | ∃ n, T.shock n = s ∧ ratioAt T z n = x},
    nextRatio T z, val T z false, val T z true, ⟨_,_,T.root,rfl,rfl⟩,
    ?_,?_,?_,⟨max (K false) (K true),?_⟩,?_,?_,?_,?_,?_⟩⟩
  · rintro _ _ ⟨n,rfl,rfl⟩
    exact rp hz n
  · rintro _ _ ⟨n,rfl,rfl⟩
    rw [h.val_eq hz hm]
    exact Z_nonneg hi _ _
  · rintro _ _ ⟨n,rfl,rfl⟩
    rw [h.val_eq hz hm]
    exact Z_nonneg hi _ _
  · rintro _ _ ⟨n,rfl,rfl⟩
    rw [h.val_eq hz hm,h.val_eq hz hm]
    exact ⟨(Z_bound hi _ _).trans (le_max_left _ _), (Z_bound hi _ _).trans (le_max_right _ _)⟩
  · rintro _ _ t ⟨n,rfl,rfl⟩ ht
    obtain ⟨j,_,hs,he⟩ := h.get_child hz hm n ht
    exact ⟨j,hs,he.symm⟩
  · rintro _ _ t ⟨n,rfl,rfl⟩ ht hr
    obtain ⟨j,hp,rfl,he⟩ := h.get_child hz hm n ht
    rw [he] at hr ⊢
    rw [h.val_eq hz hm,Z,zero_on_rise M T hz false j (by
      rw [hp,h.weight_eq hz,h.weight_eq hz]; exact (rises (rp hz n) hr).1),mul_zero,zero_div]
  · rintro _ _ t ⟨n,rfl,rfl⟩ ht hr
    obtain ⟨j,hp,rfl,he⟩ := h.get_child hz hm n ht
    rw [he] at hr ⊢
    rw [h.val_eq hz hm,Z,zero_on_rise M T hz true j (by
      rw [hp,h.weight_eq hz,h.weight_eq hz]; exact (rises (rp hz j) hr).2),mul_zero,zero_div]
  · rintro _ _ ⟨n,rfl,rfl⟩
    exact h.value_recur hz hm n false
  · rintro _ _ ⟨n,rfl,rfl⟩
    exact h.value_recur hz hm n true

end Matches
end MarkovEquilibrium.Revision.Seven
