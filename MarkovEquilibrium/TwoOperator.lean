import MarkovEquilibrium.TwoCompact

/-! Theorem 2, Step 3. Construction of the integral operator and a Schauder
fixed point with continuous clamping policies. -/
noncomputable section
namespace MarkovEquilibrium.TwoCompact.Setup
open Real Set Filter TwoAcyclic
open scoped Topology
variable {S : Type*} [Fintype S] (d : Setup S)

def V (F : d.domain) (h : Bool) (s : S) (x : d.I) :=
  d.g h s x + d.β * ∑ t, d.P s t * F.val h t x

lemma controlled (F : d.domain) (h : Bool) (s : S) : d.Good h (F.val h s) := F.property h s

lemma V_joint (h : Bool) (s : S) : Continuous (fun q : d.domain × d.I => d.V q.1 h s q.2) := by
  apply ((d.cont h s).comp (continuous_subtype_val.comp continuous_snd)).add
  apply continuous_const.mul
  apply continuous_finset_sum
  intro t _
  apply continuous_const.mul
  have cf : Continuous (fun q : d.domain × d.I => q.1.val h t) :=
    (continuous_apply t).comp ((continuous_apply h).comp (continuous_subtype_val.comp continuous_fst))
  exact continuous_eval.comp (cf.prodMk continuous_snd)

lemma V_cont (F : d.domain) (h : Bool) (s : S) : Continuous (d.V F h s) :=
  (d.V_joint h s).comp (continuous_const.prodMk continuous_id')

lemma V_range (F : d.domain) (h : Bool) (s : S) (x : d.I) :
    d.g h s x ≤ d.V F h s x ∧ d.V F h s x ≤ d.g h s x + d.β*d.M h := by
  have h₁ : 0 ≤ ∑ t, d.P s t * F.val h t x :=
    Finset.sum_nonneg (fun t _ => mul_nonneg (d.hp s t) ((d.controlled F h t).1 x).1)
  have h₂ : (∑ t, d.P s t * F.val h t x) ≤ d.M h := calc
    _ ≤ ∑ t, d.P s t * d.M h := Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left ((d.controlled F h t).1 x).2 (d.hp s t)
    _ = d.M h := by rw [← Finset.sum_mul,d.row,one_mul]
  exact ⟨le_add_of_nonneg_right (mul_nonneg d.hβ.le h₁),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ d.hβ.le)⟩

lemma V_modulus (F : d.domain) (h : Bool) (s : S) (δ ε : ℝ) (he : 0 < ε)
    (hc : d.Control δ ε) (x y : d.I) (hxy : dist x y < δ) :
    |d.V F h s x - d.V F h s y| ≤ ε := by
  have hh : |(∑ t, d.P s t * F.val h t x) - ∑ t, d.P s t * F.val h t y| ≤ ε := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ t, d.P s t * ε := by
        apply Finset.sum_le_sum
        intro t _
        rw [←mul_sub,abs_mul,abs_of_nonneg (d.hp _ _)]
        exact mul_le_mul_of_nonneg_left ((d.controlled F h t).2.2 _ _ he hc x y hxy) (d.hp _ _)
      _ = ε := by rw [← Finset.sum_mul,d.row,one_mul]
  unfold V
  rw [add_sub_add_comm,←mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos d.hβ]
  exact (add_le_add (hc h s x y hxy) (mul_le_mul_of_nonneg_left hh d.hβ.le)).trans_eq (by ring)

theorem V_strict (F : d.domain) (h : Bool) (s : S) :
    StrictMono (fun x : d.I => d.w h x * d.V F h s x) := by
  have he : ∀ x : d.I, d.w h x * d.V F h s x =
      d.w h x * d.g h s x + d.β * ∑ t, d.P s t * (d.w h x * F.val h t x) := by
    intro x
    rw [V,mul_add,mul_left_comm (d.w h x) d.β,Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro t _
    ring
  intro x y hxy
  dsimp only
  rw [he,he]
  exact add_lt_add_of_lt_of_le (d.strict h s x.property y.property (show x.val < y.val from hxy))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _ =>
      mul_le_mul_of_nonneg_left ((d.controlled F h t).2.1 x y hxy.le) (d.hp _ _))) d.hβ.le)

lemma V_sep (F : d.domain) (s : S) (x y : d.I)
    (hx : d.V F false s x ≤ 0) (hy : d.V F true s y ≤ 0) : x < y :=
  d.sep s x y ((d.V_range F false s x).1.trans hx) ((d.V_range F true s y).1.trans hy)

theorem zero_exists (F : d.domain) (h : Bool) (s : S) : ∃! x, d.V F h s x = 0 := by
  let l : d.I := ⟨d.l,le_rfl,d.lu.le⟩
  let u : d.I := ⟨d.u,d.lu.le,le_rfl⟩
  have hl : d.V F false s l < 0 := (d.V_range F false s l).2.trans_lt (d.low s)
  have hu : d.V F true s u < 0 := (d.V_range F true s u).2.trans_lt (d.high s)
  have hl' : 0 < d.V F true s l :=
    lt_of_not_ge (fun hh => (lt_irrefl l) (d.V_sep F s l l hl.le hh))
  have hu' : 0 < d.V F false s u :=
    lt_of_not_ge (fun hh => (lt_irrefl u) (d.V_sep F s u u hh hu.le))
  letI : PreconnectedSpace d.I := Subtype.preconnectedSpace isPreconnected_Icc
  have ex : ∃ x, d.V F h s x = 0 := by
    cases h
    · exact intermediate_value_univ l u (d.V_cont F false s) ⟨hl.le,hu'.le⟩
    · exact intermediate_value_univ u l (d.V_cont F true s) ⟨hu.le,hl'.le⟩
  obtain ⟨x,hx⟩ := ex
  refine ⟨x,hx,?_⟩
  intro y hy
  apply (d.V_strict F h s).injective
  simp only [hy,hx,mul_zero]

def zeroAt (F : d.domain) (h : Bool) (s : S) := (d.zero_exists F h s).exists.choose

lemma zero_val (F : d.domain) (h : Bool) (s : S) :
    d.V F h s (d.zeroAt F h s) = 0 := (d.zero_exists F h s).exists.choose_spec

theorem zero_cont (h : Bool) (s : S) : Continuous (fun F => d.zeroAt F h s) := by
  rw [continuous_iff_isClosed]
  intro A hA
  let R : Set (d.domain × d.I) := {q | d.V q.1 h s q.2 = 0}
  have hr : IsClosed R := isClosed_eq (d.V_joint h s) continuous_const
  have eq : (fun F => d.zeroAt F h s) ⁻¹' A = Prod.fst '' (R ∩ Prod.snd ⁻¹' A) := by
    ext F
    constructor
    · intro hF
      exact ⟨(F,d.zeroAt F h s),⟨d.zero_val F h s,hF⟩,rfl⟩
    · rintro ⟨⟨G,x⟩,⟨hx,ha⟩,rfl⟩
      change d.zeroAt G h s ∈ A
      rw [(d.zero_exists G h s).unique (d.zero_val G _ _) hx]
      exact ha
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (hr.inter (hA.preimage continuous_snd))

lemma zeros_lt (F : d.domain) (s : S) : d.zeroAt F false s < d.zeroAt F true s :=
  d.V_sep F s _ _ (d.zero_val F false s).le (d.zero_val F true s).le

def L (F : d.domain) (s : S) (x : ℝ) : d.I :=
  let a := d.zeroAt F false s
  let b := d.zeroAt F true s
  let hx := clamp_mem (show a.val ≤ b.val from (d.zeros_lt F s).le) x
  ⟨clamp a b x,a.property.1.trans hx.1, hx.2.trans b.property.2⟩

theorem L_cont (F : d.domain) (s : S) : Continuous (d.L F s) :=
  (clamp_continuous _ _).subtype_mk _

theorem L_joint (s : S) : Continuous (fun q : d.domain × d.I => d.L q.1 s q.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp ((d.zero_cont false s).comp continuous_fst)).max
    ((continuous_subtype_val.comp ((d.zero_cont true s).comp continuous_fst)).min
      (continuous_subtype_val.comp continuous_snd))

theorem L_bounds (F : d.domain) (s : S) (x : ℝ) :
    d.zeroAt F false s ≤ d.L F s x ∧ d.L F s x ≤ d.zeroAt F true s :=
  clamp_mem (show (d.zeroAt F false s).val ≤ (d.zeroAt F true s).val from (d.zeros_lt F s).le) x

theorem selected_nonneg (F : d.domain) (h : Bool) (s : S) (x : ℝ) :
    0 ≤ d.V F h s (d.L F s x) := by
  cases h
  · have hh := (d.V_strict F false s).monotone (d.L_bounds F s x).1
    simp only [d.zero_val,mul_zero] at hh
    exact nonneg_of_mul_nonneg_right hh (d.pos _)
  · have hh := (d.V_strict F true s).monotone (d.L_bounds F s x).2
    simp only [d.zero_val,mul_zero] at hh
    exact nonneg_of_mul_nonpos_right hh (d.neg _)

lemma clamp_mono (a b : ℝ) : Monotone (clamp a b) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

lemma clamp_dist (a b x y : ℝ) : |clamp a b x - clamp a b y| ≤ |x-y| := by
  unfold clamp
  simp only [abs_le,max_def,min_def]
  split_ifs <;> constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)]

theorem selected_mono (F : d.domain) (h : Bool) (s : S) (x y : ℝ) (hxy : x ≤ y) :
    d.w h x * d.V F h s (d.L F s x) ≤ d.w h y * d.V F h s (d.L F s y) := by
  let a := (d.zeroAt F false s).val
  let b := (d.zeroAt F true s).val
  have hab : a ≤ b := (d.zeros_lt F s).le
  by_cases same : d.L F s x = d.L F s y
  · rw [same]
    exact mul_le_mul_of_nonneg_right (d.mono h hxy) (d.selected_nonneg F h s y)
  have hx : x ≤ b := by
    by_contra! hx
    apply same
    apply Subtype.ext
    change clamp a b x = clamp a b y
    rw [clamp,clamp,min_eq_left hx.le,min_eq_left (hx.le.trans hxy)]
  have hy : a ≤ y := by
    by_contra! hy
    apply same
    apply Subtype.ext
    change clamp a b x = clamp a b y
    rw [clamp,clamp,max_eq_left ((min_le_right b x).trans (hxy.trans hy.le)),
      max_eq_left ((min_le_right b y).trans hy.le)]
  have hx' : x ≤ (d.L F s x).val := (le_min hx le_rfl).trans (le_max_right a _)
  have hy' : (d.L F s y).val ≤ y := max_le hy (min_le_right b y)
  have hcl : d.L F s x ≤ d.L F s y := clamp_mono a b hxy
  exact (mul_le_mul_of_nonneg_right (d.mono h hx') (d.selected_nonneg F h s x)).trans
    (((d.V_strict F h s).monotone hcl).trans
      (mul_le_mul_of_nonneg_right (d.mono h hy') (d.selected_nonneg F h s y)))

def updated (F : d.domain) (h : Bool) (s : S) : C(d.I,ℝ) :=
  ⟨fun x => d.V F h s (d.L F s x),
   (d.V_cont F h s).comp ((d.L_cont F s).comp continuous_subtype_val)⟩

lemma updated_good (F : d.domain) (h : Bool) (s : S) : d.updated F h s ∈ d.slot h := by
  refine ⟨fun x => ⟨d.selected_nonneg F h s x,?_⟩, fun x y hxy => d.selected_mono F h s x y hxy,?_⟩
  · apply (d.V_range F h s _).2.trans
    linarith only [d.cap h s (d.L F s x)]
  · intro δ ε he hc x y hxy
    apply d.V_modulus F h s _ _ he hc
    change dist (clamp _ _ x.val) (clamp _ _ y.val) < δ
    rw [Real.dist_eq]
    exact (clamp_dist _ _ _ _).trans_lt (by rw [←Real.dist_eq]; exact hxy)

def update (F : d.domain) : d.domain := ⟨d.updated F,d.updated_good F⟩

lemma update_continuous : Continuous d.update := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro h
  apply continuous_pi
  intro s
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (d.V_joint h s).comp (continuous_fst.prodMk (d.L_joint s))

theorem fixed [Nonempty S] : ∃ F : d.domain, d.update F = F :=
  schauder d.domain d.domain_nonempty d.domain_compact d.domain_convex d.update d.update_continuous

lemma clamp_again (F : d.domain) (s : S) (x : ℝ) :
    d.L F s (d.L F s x).val = d.L F s x :=
  Subtype.ext (clamp_fixed (show (d.L F s x).val ∈
    Icc (d.zeroAt F false s).val (d.zeroAt F true s).val from d.L_bounds F s x))

def bands (F : d.domain) (s : S) : Band where
  a := (d.zeroAt F false s).val
  b := (d.zeroAt F true s).val
  lt := d.zeros_lt F s
  H₁ := d.V F false s ∘ d.L F s
  H₂ := d.V F true s ∘ d.L F s
  cont₁ := (d.V_cont F false s).comp (d.L_cont F s)
  cont₂ := (d.V_cont F true s).comp (d.L_cont F s)
  pos₁ := d.selected_nonneg F false s
  pos₂ := d.selected_nonneg F true s
  zero₁ := by
    have he : d.L F s (d.zeroAt F false s).val = d.zeroAt F false s :=
      Subtype.ext (clamp_fixed ⟨le_rfl, (d.zeros_lt F s).le⟩)
    exact (congrArg (d.V F false s) he).trans (d.zero_val F false s)
  zero₂ := by
    have he : d.L F s (d.zeroAt F true s).val = d.zeroAt F true s :=
      Subtype.ext (clamp_fixed ⟨(d.zeros_lt F s).le, le_rfl⟩)
    exact (congrArg (d.V F true s) he).trans (d.zero_val F true s)
  fixed₁ := fun k => congrArg (d.V F false s) (d.clamp_again F s k)
  fixed₂ := fun k => congrArg (d.V F true s) (d.clamp_again F s k)

theorem stationary [Nonempty S] :
    ∃ H : S → Band, ∀ s,
      (∀ k, (H s).H₁ k = d.g false s ((H s).L k) +
        d.β * ∑ t, d.P s t * (H t).H₁ ((H s).L k)) ∧
      (∀ k, (H s).H₂ k = d.g true s ((H s).L k) +
        d.β * ∑ t, d.P s t * (H t).H₂ ((H s).L k)) := by
  obtain ⟨F,hF⟩ := d.fixed
  have h : ∀ s k h, d.V F h s (d.L F s k) = d.g h s (d.L F s k) +
      d.β * ∑ t, d.P s t * d.V F h t (d.L F t (d.L F s k)) := by
    intro s k h
    unfold V
    congr 2
    apply Finset.sum_congr rfl
    intro t _
    exact congrArg (fun v : ℝ => d.P s t * v)
      (congrArg (fun U : d.domain => U.val h t (d.L F s k)) hF.symm)
  exact ⟨d.bands F, fun s => ⟨fun k => h s k false, fun k => h s k true⟩⟩

end MarkovEquilibrium.TwoCompact.Setup
