import MarkovEquilibrium.TwoAcyclic
import MarkovEquilibrium.Schauder

/-!
Theorem 2, Step 2. Compact convex domain of continuation values.
We use the common modulus of continuity of the flows instead of derivatives.
The second integrating factor is signed negatively, so both weighted functions
are increasing.
-/
noncomputable section
namespace MarkovEquilibrium.TwoCompact
open Real Set Filter TwoAcyclic
open scoped Topology
variable {S : Type*} [Fintype S]

structure Setup (S : Type*) [Fintype S] where
  β : ℝ
  P : S → S → ℝ
  g : Bool → S → ℝ → ℝ
  w : Bool → ℝ → ℝ
  l : ℝ
  u : ℝ
  M : Bool → ℝ
  hβ : 0 < β
  lt : β < 1
  hp : ∀ s t, 0 ≤ P s t
  row : ∀ s, ∑ t, P s t = 1
  lu : l < u
  hm : ∀ h, 0 ≤ M h
  cap : ∀ h s x, g h s x ≤ (1-β)*M h
  cont : ∀ h s, Continuous (g h s)
  low : ∀ s, g false s l + β*M false < 0
  high : ∀ s, g true s u + β*M true < 0
  sep : ∀ s x y, g false s x ≤ 0 → g true s y ≤ 0 → x < y
  pos : ∀ x, 0 < w false x
  neg : ∀ x, w true x < 0
  mono : ∀ h, Monotone (w h)
  strict : ∀ h s, StrictMonoOn (fun k => w h k * g h s k) (Icc l u)

namespace Setup
variable (d : Setup S)
abbrev I := ↥(Icc d.l d.u)
abbrev Space := Bool → S → C(d.I,ℝ)
def Control (δ ε : ℝ) := ∀ h s (x y : d.I), dist x y < δ →
    |d.g h s x - d.g h s y| ≤ (1-d.β)*ε

theorem control_exists [Nonempty S] (ε : ℝ) (he : 0 < ε) : ∃ δ > 0, d.Control δ ε := by
  have hpos := mul_pos (sub_pos.mpr d.lt) he
  have hall : ∀ i : Bool × S, ∃ δ > 0, ∀ x y : d.I, dist x y < δ →
      |d.g i.1 i.2 x - d.g i.1 i.2 y| ≤ (1-d.β)*ε := by
    intro i
    have hc : Continuous fun x : d.I => d.g i.1 i.2 x := (d.cont _ _).comp continuous_subtype_val
    obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hc) _ hpos
    exact ⟨δ,hδ,fun x y hxy => by simpa only [Real.dist_eq] using (h hxy).le⟩
  choose δ hp hd using hall
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  exact ⟨δ i,hp i,fun h s x y hxy => hd (h,s) x y (hxy.trans_le (hi _ (Finset.mem_univ _)))⟩

def Good (h : Bool) (f : d.I → ℝ) : Prop :=
  (∀ x, f x ∈ Icc 0 (d.M h)) ∧
  (∀ x y : d.I, x ≤ y → d.w h x * f x ≤ d.w h y * f y) ∧
  ∀ δ ε : ℝ, 0 < ε → d.Control δ ε → ∀ x y : d.I, dist x y < δ → |f x - f y| ≤ ε

def slot (h : Bool) : Set C(d.I,ℝ) := {f | d.Good h f}
def domain : Set d.Space := {F | ∀ h s, F h s ∈ d.slot h}

lemma condition_compact [Nonempty S] (h : Bool) : IsCompact (d.slot h) := by
  let A := {f : d.I → ℝ | d.Good h f}
  have he : UniformEquicontinuous (fun f : A => f.val) := by
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε he
    obtain ⟨δ,hδ,hc⟩ := d.control_exists (ε/2) (by linarith)
    refine ⟨δ,hδ,?_⟩
    intro x y hxy f
    rw [Real.dist_eq]
    exact (f.property.2.2 _ _ (by linarith) hc x y hxy).trans_lt (by linarith)
  have eq : ContinuousMap.toFun '' d.slot h = A := by
    ext f
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact hg
    · intro hf
      exact ⟨⟨f,he.equicontinuous.continuous ⟨f,hf⟩⟩,hf,rfl⟩
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · rw [eq]
    have hclosed : IsClosed A := by
      apply isClosed_iff_frequently.mpr
      intro f hf
      have h₁ : ∀ x, f x ∈ Icc 0 (d.M h) := by
        intro x
        exact isClosed_Icc.mem_of_frequently_of_tendsto
          (hf.mono (fun _ hg => hg.1 x)) (continuous_apply x).continuousAt
      refine ⟨h₁, ?_, ?_⟩
      · intro x y hxy
        exact (isClosed_le (continuous_const.mul (continuous_apply x))
          (continuous_const.mul (continuous_apply y))).mem_of_frequently_of_tendsto
          (hf.mono (fun _ hg => hg.2.1 x y hxy)) tendsto_id
      · intro δ ε hε hc x y hxy
        exact (isClosed_le ((continuous_apply x).sub (continuous_apply y)).abs
          continuous_const).mem_of_frequently_of_tendsto
          (hf.mono (fun _ hg => hg.2.2 δ ε hε hc x y hxy)) tendsto_id
    exact (isCompact_univ_pi (fun _ : d.I => isCompact_Icc (a := 0) (b := d.M h))).of_isClosed_subset
      hclosed (fun _ hf x _ => hf.1 x)
  · exact he.equicontinuous.comp (fun f : d.slot h => (⟨f.val,f.property⟩ : A))

theorem domain_nonempty : d.domain.Nonempty := by
  refine ⟨0,fun _ _ => ⟨fun _ => ⟨le_rfl,d.hm _⟩,?_,?_⟩⟩
  · intro x y _
    simp
  · intro δ ε hε _ _ _ _
    simpa using hε.le

lemma domain_eq : d.domain =
    Set.pi univ (fun h => Set.pi (univ : Set S) (fun _ => d.slot h)) := by
  ext F
  simp [domain,Set.mem_pi]

theorem domain_compact [Nonempty S] : IsCompact d.domain := by
  rw [domain_eq]
  exact isCompact_univ_pi (fun h => isCompact_univ_pi (fun _ => d.condition_compact h))

theorem domain_convex : Convex ℝ d.domain := by
  intro F hf G hg a b ha hb hab h s
  have f : d.Good h (F h s) := hf h s
  have g : d.Good h (G h s) := hg h s
  constructor
  · intro x
    change a*F h s x + b*G h s x ∈ Icc (0:ℝ) (d.M h)
    exact convex_Icc _ _ (f.1 x) (g.1 x) ha hb hab
  constructor
  · intro x y hxy
    change d.w h x * (a*F h s x+b*G h s x) ≤ d.w h y * (a*F h s y+b*G h s y)
    linarith only [mul_le_mul_of_nonneg_left (f.2.1 x y hxy) ha,
      mul_le_mul_of_nonneg_left (g.2.1 x y hxy) hb]
  · intro δ ε he hc x y hxy
    change |(a*F h s x+b*G h s x)-(a*F h s y+b*G h s y)| ≤ ε
    obtain ⟨fl,fu⟩ := abs_le.mp (f.2.2 _ _ he hc x y hxy)
    obtain ⟨gl,gu⟩ := abs_le.mp (g.2.2 _ _ he hc x y hxy)
    apply abs_le.mpr
    constructor
    · linarith only [mul_le_mul_of_nonneg_left fl ha,mul_le_mul_of_nonneg_left gl hb,
        congrArg (fun z : ℝ => z*ε) hab]
    · linarith only [mul_le_mul_of_nonneg_left fu ha,mul_le_mul_of_nonneg_left gu hb,
        congrArg (fun z : ℝ => z*ε) hab]

end Setup
end MarkovEquilibrium.TwoCompact
