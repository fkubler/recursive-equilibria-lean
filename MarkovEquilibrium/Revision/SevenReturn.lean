import MarkovEquilibrium.Revision.SevenWealth
import MarkovEquilibrium.Revision.SevenStops
/-! Appendix B.3, Step 1. Long returns and the invariant interval. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven.Policy
open Shock Game Set
set_option maxHeartbeats 1800000
variable (p : Policy) {x : ℝ} {s : Shock}
lemma aa : 0 < P a a := by norm_num [P]
lemma ac : 0 < P a c := by norm_num [P]
lemma ad : 0 < P a d := by norm_num [P]
lemma ae : 0 < P a e := by norm_num [P]
lemma ba : 0 < P b a := by norm_num [P]
lemma b₁ (hx : x ∈ p.reach b) : p.Z₁ b x = A b x v₀ + 9/10*p.Z₁ a (p.L a x) := by
  simpa [sum_shock,P] using p.rec₁ hx
lemma b₂ (hx : x ∈ p.reach b) : p.Z₂ b x = B b x + 9/10*p.Z₂ a (p.L a x) := by
  simpa [sum_shock,P] using p.rec₂ hx
lemma cc : 0 < P c c := by norm_num [P]
lemma cd : 0 < P c d := by norm_num [P]
lemma db : 0 < P d b := by norm_num [P]
lemma d₁ (hx : x ∈ p.reach d) : p.Z₁ d x = A d x v₀ + 9/10*p.Z₁ b (p.L b x) := by
  simpa [sum_shock,P] using p.rec₁ hx
lemma d₂ (hx : x ∈ p.reach d) : p.Z₂ d x = B d x + 9/10*p.Z₂ b (p.L b x) := by
  simpa [sum_shock,P] using p.rec₂ hx
lemma ef : 0 < P e f := by norm_num [P]
lemma e₁ (hx : x ∈ p.reach e) : p.Z₁ e x = A e x v₀ + 9/10*p.Z₁ f (p.L f x) := by
  simpa [sum_shock,P] using p.rec₁ hx
lemma e₂ (hx : x ∈ p.reach e) : p.Z₂ e x = B e x + 9/10*p.Z₂ f (p.L f x) := by
  simpa [sum_shock,P] using p.rec₂ hx
lemma fg : 0 < P f g := by norm_num [P]
lemma f₁ (hx : x ∈ p.reach f) : p.Z₁ f x = A f x v₀ + 9/10*p.Z₁ g (p.L g x) := by
  simpa [sum_shock,P] using p.rec₁ hx
lemma f₂ (hx : x ∈ p.reach f) : p.Z₂ f x = B f x + 9/10*p.Z₂ g (p.L g x) := by
  simpa [sum_shock,P] using p.rec₂ hx
lemma ga : 0 < P g a := by norm_num [P]
lemma g₁ (hx : x ∈ p.reach g) : p.Z₁ g x = A g x v₀ + 9/10*p.Z₁ a (p.L a x) := by
  simpa [sum_shock,P] using p.rec₁ hx
lemma g₂ (hx : x ∈ p.reach g) : p.Z₂ g x = B g x + 9/10*p.Z₂ a (p.L a x) := by
  simpa [sum_shock,P] using p.rec₂ hx

lemma f_small (hx : x ∈ p.reach f) : x < 71/100 := by
  apply lt_of_not_ge
  intro h
  linarith only [f_exclude h,p.bound₂ (p.step hx fg),p.nn₂ hx,p.f₂ hx]

lemma g_large (hx : x ∈ p.reach g) : 99/100 < x := by
  apply lt_of_not_ge
  intro h
  linarith only [g_exclude (p.pos hx) h,p.bound₁ (p.step hx ga),p.nn₁ hx,p.g₁ hx]

lemma at_g (hx : x ∈ p.reach f) :
    p.L g x ∈ Icc (99/100) 1 ∧ p.Z₁ g (p.L g x) = 0 := by
  have hg := p.step hx fg
  have hl := p.g_large hg
  have h0 := p.up hx fg (show x < p.L g x by linarith only [p.f_small hx,hl])
  refine ⟨⟨hl.le,le_of_not_gt ?_⟩,h0⟩
  intro h
  exact h0.not_gt ((add_pos_of_pos_of_nonneg (Ag h)
    (p.immediate p.Z₁ p.nn₁ hg)).trans_eq (p.rec₁ hg).symm)

def S : Set ℝ := p.reach a ∩ Icc r 6

lemma at_a (hx : x ∈ p.reach s) (h : 0 < P s a) (hI : x ∈ Icc r 6) :
    p.L a x ∈ p.S ∧ x ≤ p.L a x ∧ (x < p.L a x → p.Z₁ a (p.L a x) = 0) := by
  have ha := p.step hx h
  have hu := p.noFall hx h fun lt => Ba (p.pos ha) (lt.trans_le hI.2)
  refine ⟨⟨ha,hI.1.trans hu,le_of_not_gt ?_⟩,hu,p.up hx h⟩
  intro lt
  exact not_lt.mpr (p.noRise hx h (fun _ => Aa lt)) (hI.2.trans_lt lt)

lemma at_c (hx : x ∈ Icc r 6) (h : x ∈ p.reach s) (st : 0 < P s c) :
    p.L c x = x := by
  have hc := p.step h st
  exact le_antisymm (p.noRise h st (fun lt => Ac (hx.1.trans lt.le)))
    (p.noFall h st (fun lt => Bc (p.pos hc) (lt.trans_le hx.2)))

lemma start_f : ∃ x, x ∈ p.reach f := by
  let R := fun s => ∃ x, x ∈ p.reach s
  have step {s t : Shock} (h : R s) (st : 0 < P s t) : R t := by
    obtain ⟨x,hx⟩ := h
    exact ⟨_,p.step hx st⟩
  have from_a (h : R a) := step (step h ae) ef
  have from_b (h : R b) := from_a (step h ba)
  have from_d (h : R d) := from_b (step h db)
  obtain ⟨s,x,hx⟩ := p.start
  have h : R s := ⟨x,hx⟩
  cases s
  · exact from_a h
  · exact from_b h
  · exact from_d (step h cd)
  · exact from_d h
  · exact step h ef
  · exact h
  · exact from_a (step h ga)

lemma after_g (hx : x ∈ p.reach f) :
    let y := p.L g x
    p.L a y ∈ p.S ∧ y ≤ p.L a y ∧ (y < p.L a y → p.Z₁ a (p.L a y) = 0) :=
  p.at_a (p.step hx fg) ga ⟨re.le.trans (eh.le.trans (p.at_g hx).1.1),
    (p.at_g hx).1.2.trans (by norm_num)⟩

lemma at_e (hx : x ∈ p.S) :
    p.L e x = 4/5 ∧ (4:ℝ)/5 ∈ p.reach e := by
  have hy := p.step hx.1 ae
  have hu : 4/5 ≤ x := (show 4/5 ≤ lo by norm_num [lo]).trans (lr.le.trans hx.2.1)
  have he : 4/5 ≤ p.L e x := by
    apply le_of_not_gt
    intro h
    exact not_lt.mpr (p.noFall hx.1 ae fun _ => Be (p.pos hy) h) (h.trans_le hu)
  have hf := p.f_small (p.step hy ef)
  have hz := p.down hy ef (by linarith only [he,hf])
  have eq : p.L e x = 4/5 := by
    apply le_antisymm _ he
    apply le_of_not_gt
    intro h
    linarith only [p.e₂ hy,hz,p.nn₂ hy,Be' h]
  exact ⟨eq,eq ▸ hy⟩

def z := p.L f (4/5)
def a7 := p.L g p.z

lemma long_start : (4:ℝ)/5 ∈ p.reach e := by
  obtain ⟨x,hx⟩ := p.start_f
  exact (p.at_e (p.after_g hx).1).2
lemma zmem : p.z ∈ p.reach f := p.step p.long_start ef
lemma a7mem : p.a7 ∈ p.reach g := p.step p.zmem fg
lemma fall_f : p.Z₂ f p.z = 0 :=
  p.down p.long_start ef ((p.f_small p.zmem).trans (by norm_num))
lemma zrange : p.z ∈ Icc (69/100) (71/100) := by
  refine ⟨le_of_not_gt ?_,(p.f_small p.zmem).le⟩
  intro h
  exact p.fall_f.not_gt ((add_pos_of_pos_of_nonneg (Bf (p.pos p.zmem) h)
    (p.immediate p.Z₂ p.nn₂ p.zmem)).trans_eq (p.rec₂ p.zmem).symm)

lemma eq65 : p.Z₁ e (4/5) = R p.z ∧ p.Z₂ e (4/5) = 0 := by
  have he : p.Z₁ g p.a7 = 0 := (p.at_g p.zmem).2
  have hb : B e (4/5) = 0 := by norm_num [B,m,C,κ,u,floor]
  constructor
  · change p.Z₁ e (4/5) = A e (4/5) v₀ + 9/10 * A f p.z v₀
    change p.Z₁ g (p.L g p.z) = 0 at he
    rw [p.e₁ p.long_start]
    change _ + _ * p.Z₁ f p.z = _
    rw [p.f₁ p.zmem,he,mul_zero,add_zero]
  · rw [p.e₂ p.long_start,hb]
    change 0 + _ * p.Z₂ f p.z = _
    rw [p.fall_f,mul_zero,add_zero]

end MarkovEquilibrium.Revision.Seven.Policy
