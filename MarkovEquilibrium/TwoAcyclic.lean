import Mathlib

/-!
Section 5.4. A continuous stationary solution of the backward continuation
equations on any graph with a natural-valued rank decreasing off absorbing
states. No monotonicity of the continuation values is imposed. The hypotheses
on the primitive flow functions are the endpoint signs and unbounded
shortfalls used in the paper. This module does not identify the resulting
values with infinite present values or assert CE optimality.
-/
noncomputable section
namespace MarkovEquilibrium.TwoAcyclic
open Set
variable {S : Type*}

def clamp (a b x : ℝ) := max a (min b x)

lemma clamp_mem {a b : ℝ} (h : a ≤ b) (x : ℝ) : clamp a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

lemma clamp_fixed {a b x : ℝ} (hx : x ∈ Icc a b) : clamp a b x = x := by
  rw [clamp, min_eq_right hx.2, max_eq_right hx.1]

theorem clamp_continuous (a b : ℝ) : Continuous (clamp a b) :=
  continuous_const.max (continuous_const.min continuous_id')

lemma clamp_up {a b x : ℝ} (h : x < clamp a b x) : clamp a b x = a := by
  unfold clamp at *
  exact max_eq_left ((min_le_right b x).trans ((lt_max_iff.mp h).resolve_right
    (not_lt.mpr (min_le_right _ _))).le)

lemma clamp_down {a b x : ℝ} (hab : a ≤ b) (h : clamp a b x < x) : clamp a b x = b := by
  unfold clamp at *
  have hbx : b < x := (min_lt_iff.mp ((le_max_right a (min b x)).trans_lt h)).resolve_right
    (lt_irrefl x)
  rw [min_eq_left hbx.le, max_eq_right hab]

/-- Endpoints and values of a single-shock policy. -/
structure Band where
  a : ℝ
  b : ℝ
  lt : a < b
  H₁ : ℝ → ℝ
  H₂ : ℝ → ℝ
  cont₁ : Continuous H₁
  cont₂ : Continuous H₂
  pos₁ : ∀ k, 0 ≤ H₁ k
  pos₂ : ∀ k, 0 ≤ H₂ k
  zero₁ : H₁ a = 0
  zero₂ : H₂ b = 0
  fixed₁ : ∀ k, H₁ (clamp a b k) = H₁ k
  fixed₂ : ∀ k, H₂ (clamp a b k) = H₂ k

namespace Band

def L (B : Band) := clamp B.a B.b
theorem continuous (B : Band) : Continuous B.L := clamp_continuous _ _
theorem complementary₁ (B : Band) {k : ℝ} (h : k < B.L k) : B.H₁ k = 0 := by
  rw [← B.fixed₁ k, clamp_up h, B.zero₁]
theorem complementary₂ (B : Band) {k : ℝ} (h : B.L k < k) : B.H₂ k = 0 := by
  rw [← B.fixed₂ k, clamp_down B.lt.le h, B.zero₂]

theorem bounded (B : Band) : ∃ M, ∀ k, B.H₁ k ≤ M ∧ B.H₂ k ≤ M := by
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := B.a) (b := B.b)).exists_isMaxOn
    (nonempty_Icc.mpr B.lt.le) (B.cont₁.max B.cont₂).continuousOn
  refine ⟨max (B.H₁ x) (B.H₂ x), fun k => ?_⟩
  have h : max (B.H₁ (B.L k)) (B.H₂ (B.L k)) ≤ max (B.H₁ x) (B.H₂ x) := hx (clamp_mem B.lt.le k)
  exact max_le_iff.mp (by simpa only [Band.L, B.fixed₁, B.fixed₂] using h)

def empty : Band where
  a := 0
  b := 1
  lt := zero_lt_one
  H₁ := fun _ => 0
  H₂ := fun _ => 0
  cont₁ := continuous_const
  cont₂ := continuous_const
  pos₁ := fun _ => le_rfl
  pos₂ := fun _ => le_rfl
  zero₁ := rfl
  zero₂ := rfl
  fixed₁ := fun _ => rfl
  fixed₂ := fun _ => rfl
end Band

/-- The last zero exists even if V has infinitely many local extrema. -/
theorem last_zero {V : ℝ → ℝ} {u : ℝ} (hc : Continuous V)
    (hl : ∃ k, V k < 0) (hu : ∀ k, u < k → 0 < V k) :
    ∃ a, a ≤ u ∧ V a = 0 ∧ ∀ k, a < k → 0 < V k := by
  obtain ⟨lo,hlo⟩ := hl
  have hlo' : lo ≤ u := le_of_not_gt (fun h => not_le.mpr (hu lo h) hlo.le)
  have hlu : lo ≤ u+1 := by linarith
  have hu' := hu (u+1) (by linarith)
  let Z := Icc lo (u+1) ∩ V ⁻¹' {0}
  have hcomp : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨r,hr,hr0⟩ := intermediate_value_Icc hlu hc.continuousOn
    (show (0:ℝ) ∈ Icc (V lo) (V (u+1)) from ⟨hlo.le, hu'.le⟩)
  obtain ⟨a,⟨ha,ha0⟩,hmax⟩ := hcomp.exists_isGreatest ⟨r,hr,hr0⟩
  change V a = 0 at ha0
  refine ⟨a,le_of_not_gt (fun h => (hu a h).ne' ha0),ha0,?_⟩
  intro k hk
  by_cases h : u < k
  · exact hu k h
  have hku : k ≤ u+1 := by linarith
  apply lt_of_not_ge
  intro hneg
  obtain ⟨x,hx,hx0⟩ := intermediate_value_Icc hku hc.continuousOn
    (show (0:ℝ) ∈ Icc (V k) (V (u+1)) from ⟨hneg,hu'.le⟩)
  exact not_le.mpr (hk.trans_le hx.1) (hmax (show x ∈ Z from
    ⟨⟨ha.1.trans (hk.le.trans hx.1),hx.2⟩,hx0⟩))

theorem first_zero {V : ℝ → ℝ} {v : ℝ} (hc : Continuous V)
    (hl : ∃ k, V k < 0) (hu : ∀ k, k < v → 0 < V k) :
    ∃ b, v ≤ b ∧ V b = 0 ∧ ∀ k, k < b → 0 < V k := by
  obtain ⟨x,hx⟩ := hl
  obtain ⟨a,ha,h0,hpos⟩ := last_zero (V := fun y => V (-y)) (u := -v)
    (hc.comp continuous_neg) ⟨-x, by simpa using hx⟩
    (fun y hy => hu (-y) (by linarith))
  refine ⟨-a, by linarith, h0, ?_⟩
  intro k hk
  simpa using hpos (-k) (by linarith)

/-- The interval selection in Theorem 3. -/
theorem band_exists {V W : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (cv : Continuous V) (cw : Continuous W)
    (nv : ∃ k, V k < 0) (nw : ∃ k, W k < 0)
    (pv : ∀ k, u < k → 0 < V k) (pw : ∀ k, k < v → 0 < W k) :
    ∃ B : Band, (∀ k, B.H₁ k = V (B.L k)) ∧ (∀ k, B.H₂ k = W (B.L k)) := by
  obtain ⟨a,ha,hva,hav⟩ := last_zero cv nv pv
  obtain ⟨b,hb,hwb,hbw⟩ := first_zero cw nw pw
  have hab := ha.trans_lt (huv.trans_le hb)
  have ha' : clamp a b a = a := clamp_fixed ⟨le_rfl,hab.le⟩
  have hb' : clamp a b b = b := clamp_fixed ⟨hab.le,le_rfl⟩
  have cv' : ∀ k, 0 ≤ V (clamp a b k) := by
    intro k
    rcases (clamp_mem hab.le k).1.eq_or_lt with e | e
    · rw [← e,hva]
    · exact (hav _ e).le
  have cw' : ∀ k, 0 ≤ W (clamp a b k) := by
    intro k
    rcases (clamp_mem hab.le k).2.eq_or_lt with e | e
    · rw [e,hwb]
    · exact (hbw _ e).le
  exact ⟨⟨a,b,hab, V ∘ clamp a b, W ∘ clamp a b, cv.comp (clamp_continuous _ _),
    cw.comp (clamp_continuous _ _), cv', cw',
    (congrArg V ha').trans hva, (congrArg W hb').trans hwb,
    fun k => congrArg V (clamp_fixed (clamp_mem hab.le k)),
    fun k => congrArg W (clamp_fixed (clamp_mem hab.le k))⟩, fun _ => rfl, fun _ => rfl⟩

/-- Primitive flow conditions. The unbounded shortfalls are only one-sided
witnesses. No conditions on the shape of the endogenous values are needed. -/
structure Data (S : Type*) where
  β : ℝ
  pos : 0 < β
  lt : β < 1
  P : S → S → ℝ
  nonneg : ∀ s t, 0 ≤ P s t
  g₁ : S → ℝ → ℝ
  g₂ : S → ℝ → ℝ
  cont₁ : ∀ s, Continuous (g₁ s)
  cont₂ : ∀ s, Continuous (g₂ s)
  short₁ : ∀ s M, ∃ k, g₁ s k < M
  short₂ : ∀ s M, ∃ k, g₂ s k < M
  signs : ∀ s, ∃ u v, u < v ∧ (∀ k, u < k → 0 < g₁ s k) ∧ (∀ k, k < v → 0 < g₂ s k)

namespace Data
variable [Fintype S] (d : Data S)

/-- The discounted conditional expectation at an inherited log weight. -/
def next (s : S) (H : S → Band) (f : Band → ℝ → ℝ) (k : ℝ) : ℝ :=
  d.β * ∑ t, d.P s t * f (H t) k

def Solves (s : S) (H : S → Band) : Prop :=
  (∀ k, (H s).H₁ k = d.g₁ s ((H s).L k) + d.next s H Band.H₁ ((H s).L k)) ∧
  (∀ k, (H s).H₂ k = d.g₂ s ((H s).L k) + d.next s H Band.H₂ ((H s).L k))

def Absorbing (s : S) : Prop := ∀ X : S → ℝ, ∑ t, d.P s t * X t = X s

/-- A topological ordering of the nonabsorbing subgraph, extended by
assigning the absorbing states rank zero. -/
def Ranked (rank : S → ℕ) : Prop :=
  ∀ s, d.Absorbing s ∨ (∀ t, d.P s t ≠ 0 → rank t < rank s)

lemma next_eq {H K : S → Band} {s : S} (h : ∀ t, d.P s t ≠ 0 → H t = K t)
    (f : Band → ℝ → ℝ) (k : ℝ) : d.next s H f k = d.next s K f k := by
  unfold next
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  by_cases hp : d.P s t = 0
  · rw [hp,zero_mul,zero_mul]
  · rw [h t hp]

lemma solve_congr {H K : S → Band} {s : S} (hs : H s = K s)
    (h : ∀ t, d.P s t ≠ 0 → H t = K t) (hsol : d.Solves s H) : d.Solves s K := by
  constructor
  · intro k
    rw [←hs,←d.next_eq h, hsol.1]
  · intro k
    rw [←hs,←d.next_eq h, hsol.2]

/-- For given future values construct the next band using the last and first
zeros. Prices, transition supports and bounds are otherwise unrestricted. -/
lemma step (s : S) (H : S → Band) :
    ∃ B : Band, (∀ k, B.H₁ k = d.g₁ s (B.L k) + d.next s H Band.H₁ (B.L k)) ∧
      (∀ k, B.H₂ k = d.g₂ s (B.L k) + d.next s H Band.H₂ (B.L k)) := by
  obtain ⟨u,v,huv,hu,hv⟩ := d.signs s
  choose M hM using fun t => (H t).bounded
  let U := d.β * ∑ t, d.P s t * M t
  have bnd : ∀ f : Band → ℝ → ℝ, (∀ t k, 0 ≤ f (H t) k ∧ f (H t) k ≤ M t) →
      ∀ k, 0 ≤ d.next s H f k ∧ d.next s H f k ≤ U := by
    intro f hf k
    exact ⟨mul_nonneg d.pos.le (Finset.sum_nonneg fun t _ =>
      mul_nonneg (d.nonneg s t) (hf t k).1),
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (hf t k).2 (d.nonneg s t)) d.pos.le⟩
  have b₁ := bnd Band.H₁ (fun t k => ⟨(H t).pos₁ k, (hM t k).1⟩)
  have b₂ := bnd Band.H₂ (fun t k => ⟨(H t).pos₂ k, (hM t k).2⟩)
  obtain ⟨i,hi⟩ := d.short₁ s (-U)
  obtain ⟨j,hj⟩ := d.short₂ s (-U)
  have ct : ∀ f : Band → ℝ → ℝ, (∀ B, Continuous (f B)) → Continuous (d.next s H f) := by
    intro f hc
    exact continuous_const.mul (continuous_finset_sum _ (fun t _ =>
      continuous_const.mul (hc (H t))))
  exact band_exists (V := fun k => d.g₁ s k + d.next s H Band.H₁ k)
    (W := fun k => d.g₂ s k + d.next s H Band.H₂ k) huv
    ((d.cont₁ s).add (ct _ Band.cont₁)) ((d.cont₂ s).add (ct _ Band.cont₂))
    ⟨i, by dsimp only; linarith [(b₁ i).2]⟩ ⟨j, by dsimp only; linarith [(b₂ j).2]⟩
    (fun k hk => add_pos_of_pos_of_nonneg (hu k hk) (b₁ k).1)
    (fun k hk => add_pos_of_pos_of_nonneg (hv k hk) (b₂ k).1)

/-- Solve the infinite absorbing tail in closed form. -/
lemma absorbing_step {s : S} (hs : d.Absorbing s) :
    ∃ B : Band, ∀ H : S → Band, H s = B → d.Solves s H := by
  obtain ⟨u,v,huv,hu,hv⟩ := d.signs s
  have hβ := sub_pos.mpr d.lt
  obtain ⟨i,hi⟩ := d.short₁ s 0
  obtain ⟨j,hj⟩ := d.short₂ s 0
  obtain ⟨B,h₁,h₂⟩ := band_exists (V := fun k => d.g₁ s k / (1-d.β))
    (W := fun k => d.g₂ s k / (1-d.β)) huv
    ((d.cont₁ s).div_const _) ((d.cont₂ s).div_const _)
    ⟨i, div_neg_of_neg_of_pos hi hβ⟩ ⟨j, div_neg_of_neg_of_pos hj hβ⟩
    (fun k hk => div_pos (hu k hk) hβ) (fun k hk => div_pos (hv k hk) hβ)
  refine ⟨B, ?_⟩
  intro H h
  constructor
  · intro k
    rw [h, next, hs (fun t => (H t).H₁ (B.L k)), h]
    change B.H₁ k = _ + d.β * B.H₁ (clamp B.a B.b k)
    rw [B.fixed₁]
    linarith [(eq_div_iff hβ.ne').mp (h₁ k)]
  · intro k
    rw [h, next, hs (fun t => (H t).H₂ (B.L k)), h]
    change B.H₂ k = _ + d.β * B.H₂ (clamp B.a B.b k)
    rw [B.fixed₂]
    linarith [(eq_div_iff hβ.ne').mp (h₂ k)]

/-- Backward induction over the topologically sorted shocks. -/
theorem stationary_bands {rank : S → ℕ} (h : d.Ranked rank) :
    ∃ H : S → Band, ∀ s, d.Solves s H := by
  classical
  have stage : ∀ n : ℕ, ∃ H : S → Band, ∀ s, rank s < n → d.Solves s H := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => Band.empty, fun s hs => (Nat.not_lt_zero _ hs).elim⟩
    | succ n ih =>
      obtain ⟨old,hold⟩ := ih
      have localStep : ∀ s, ∃ B : Band, (rank s < n → B = old s) ∧
          (rank s = n → ∀ H : S → Band, H s = B →
            (∀ t, rank t < n → H t = old t) → d.Solves s H) := by
        intro s
        by_cases hr : rank s < n
        · exact ⟨old s, fun _ => rfl, fun he => (hr.ne he).elim⟩
        rcases h s with hs | hs
        · obtain ⟨B,hB⟩ := d.absorbing_step hs
          exact ⟨B, fun ht => (hr ht).elim, fun _ H hh _ => hB H hh⟩
        obtain ⟨B,h₁,h₂⟩ := d.step s old
        refine ⟨B, fun ht => (hr ht).elim, ?_⟩
        intro he H hh hprev
        have ht : ∀ t, d.P s t ≠ 0 → H t = old t :=
          fun t hp => hprev t (by rw [← he]; exact hs t hp)
        constructor
        · intro k
          rw [hh,d.next_eq ht,h₁]
        · intro k
          rw [hh,d.next_eq ht,h₂]
      choose K hk using localStep
      refine ⟨K, ?_⟩
      intro s hsr
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hsr) with hr | hr
      · apply d.solve_congr ((hk s).1 hr).symm _ (hold s hr)
        intro t hp
        rcases h s with hs | hs
        · have eq : t = s := by
            by_contra ne
            have eq := hs (fun u => if u = t then 1 else 0)
            simp [Ne.symm ne] at eq
            exact hp eq
          exact eq ▸ ((hk t).1 (eq.symm ▸ hr)).symm
        · exact ((hk t).1 ((hs t hp).trans hr)).symm
      · exact (hk s).2 hr K rfl (fun t ht => (hk t).1 ht)
  obtain ⟨H,hH⟩ := stage (Finset.univ.sup rank + 1)
  exact ⟨H, fun s => hH s (Nat.lt_succ_of_le (Finset.le_sup (f := rank) (Finset.mem_univ s)))⟩

end Data
end MarkovEquilibrium.TwoAcyclic
