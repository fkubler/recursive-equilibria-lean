import MarkovEquilibrium.Revision.SevenPlan
import MarkovEquilibrium.Revision.MixedSupport

/-! The actual inherited state distinguishes the returns away from the
calibration. At the calibration two nodes with the same state disagree. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven
open Model Shock Label Classical Set PaperCE
open Mixed (weights weights_inj)
set_option maxHeartbeats 1800000
namespace Run
variable (r : Run)

def Markov (z : AllocationPrices Bool r.Node) : Prop :=
  Equilibrium r.E r.T z ∧ ∃ c : Shock × (Bool → ℝ) → Bool → ℝ,
    (∀ s i, 0 < c s i) ∧ ∀ n i, c (reducedState r.E r.T z n) i = z.consumption i n

lemma weight (v : r.Node) : nodeWeights r.E r.T r.plan v = weights (r.ratio v) := by
  have h : nodeQ r.E r.T r.plan v =
      fun i => (r.l v)⁻¹ * (if i then (1:ℝ) else r.ratio v ^ 3)⁻¹ := by
    funext i
    rw [r.q, factor, mul_inv]
  rw [nodeWeights, h, Restriction.normalizedInverse_scale _ (inv_ne_zero (r.lp v).ne')]
  rfl

lemma finite : (Support r.E r.T r.plan).Finite := by
  apply (Set.finite_range (fun j => weights (r.t j))).subset
  rintro _ ⟨v,rfl⟩
  exact ⟨r.label v, (r.weight v).symm⟩

def predict (s : Shock) (x : ℝ) : ℝ :=
  match s with
  | a => if x = r.X ∨ x = 1 then r.X else r.x
  | b => r.y
  | c => x
  | d => 921/1000
  | e => 4/5
  | f => r.z
  | g => 1

lemma predict_step (hx : r.x ≠ 1) (l : Label) (s : Shock) (hp : 0 < P (st l) s) :
    r.t (step l s) = r.predict s (r.t l) := by
  have hy : r.y ≠ r.X := by linarith [r.yhi,r.Xhi]
  have hy' : r.y ≠ 1 := by linarith [r.yhi]
  cases l <;> cases s <;> norm_num [st,P] at hp
  all_goals simp [step,t,predict,hx,r.xX.ne,hy,hy']

lemma predict_node (hx : r.x ≠ 1) (v : r.Node) :
    r.ratio v = r.predict (r.T.shock v) (r.ratio (r.T.parent v)) := by
  unfold ratio
  rw [r.transition v, r.predict_step hx _ _ (r.possible v)]

lemma markov (hx : r.x ≠ 1) : r.Markov r.plan := by
  let C' : Shock × (Bool → ℝ) → Bool → ℝ :=
    fun s => if h : ∃ v, reducedState r.E r.T r.plan v = s then
      fun i => r.plan.consumption i (Classical.choose h) else fun _ => 1
  refine ⟨r.equilibrium,C',?_,?_⟩
  · intro s i
    dsimp only [C']
    split
    · exact r.cp i _
    exact one_pos
  · intro n i
    have h : ∃ v, reducedState r.E r.T r.plan v = reducedState r.E r.T r.plan n := ⟨n,rfl⟩
    dsimp only [C']
    rw [dif_pos h]
    let v := Classical.choose h
    have he : reducedState r.E r.T r.plan v = reducedState r.E r.T r.plan n := Classical.choose_spec h
    have hs : r.T.shock v = r.T.shock n := congrArg Prod.fst he
    have hw : nodeWeights r.E r.T r.plan (r.T.parent v) =
        nodeWeights r.E r.T r.plan (r.T.parent n) := congrArg Prod.snd he
    rw [r.weight,r.weight] at hw
    change C (r.T.shock v) (r.ratio v) i = C (r.T.shock n) (r.ratio n) i
    rw [r.predict_node hx v, r.predict_node hx n,hs,weights_inj (r.rp _) (r.rp _) hw]

end Run

def hitD : base.Node := CanonicalTree.child base.E a base.T.root
  ⟨d,by change 0 < P a d; norm_num [P]⟩
def hitB : base.Node := CanonicalTree.child base.E a hitD
  ⟨b,by change 0 < P d b; norm_num [P]⟩
def hitE : base.Node := CanonicalTree.child base.E a base.T.root
  ⟨e,by change 0 < P a e; norm_num [P]⟩
def hitF : base.Node := CanonicalTree.child base.E a hitE
  ⟨f,by change 0 < P e f; norm_num [P]⟩
def hitG : base.Node := CanonicalTree.child base.E a hitF
  ⟨g,by change 0 < P f g; norm_num [P]⟩
def hitA : base.Node := CanonicalTree.child base.E a hitG
  ⟨a,by change 0 < P g a; norm_num [P]⟩

lemma collision : ¬ base.Markov base.plan := by
  rintro ⟨_,f,_,hf⟩
  have hs : reducedState base.E base.T base.plan base.T.root =
      reducedState base.E base.T base.plan hitA := by
    unfold reducedState
    rw [base.weight,base.weight]
    rfl
  have he := hf base.T.root true
  rw [hs,hf] at he
  change C a (11898873/10000000) true = C a 1 true at he
  norm_num [C,u] at he

theorem theorem3b : Equilibrium base.E base.T base.plan ∧
    (Support base.E base.T base.plan).Finite ∧ (Support base.E base.T base.plan).ncard = 6 ∧
    ¬ base.Markov base.plan := by
  refine ⟨base.equilibrium,base.finite,?_,collision⟩
  let S : Set ℝ := {1, 11898873/10000000, 921/1000, 92/100, 4/5, 7/10}
  have hpos : ∀ x ∈ S, 0 < x := by
    intro x hx
    simp only [S,mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with h|h|h|h|h|h <;> subst x <;> norm_num
  have he : Support base.E base.T base.plan = weights '' S := by
    ext w
    constructor
    · rintro ⟨v,rfl⟩
      refine ⟨base.ratio v,?_,(base.weight v).symm⟩
      unfold Run.ratio
      cases base.label v <;> simp [Run.t,base,S]
    · rintro ⟨x,hx,rfl⟩
      simp only [S,mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with h|h|h|h|h|h <;> subst x
      · exact ⟨_,base.weight base.T.root⟩
      · exact ⟨_,base.weight hitA⟩
      · exact ⟨_,base.weight hitD⟩
      · exact ⟨_,base.weight hitB⟩
      · exact ⟨_,base.weight hitE⟩
      · exact ⟨_,base.weight hitF⟩
  have hi : S.InjOn weights := fun x hx y hy => weights_inj (hpos _ hx) (hpos _ hy)
  rw [he,ncard_image_of_injOn hi]
  dsimp [S]
  iterate 5 rw [Set.ncard_insert_of_not_mem (by norm_num)]
  norm_num

end MarkovEquilibrium.Revision.Seven
