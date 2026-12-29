import MarkovEquilibrium.BranchReduction
import MarkovEquilibrium.BranchGenericLocal

/-!
# Arbitrary branch primitives for Appendix A.2

The underlying event tree is the one in BranchTree. The new parameters
implement (28) exactly, with common *real* risk aversion and equal shares
of pledgeable income. The parameter κ affects only the root. The branch
market has free positive incoming weights with no normalization.
-/
noncomputable section
namespace MarkovEquilibrium.Revision.Branches
open Model FinitePrimitives Branch
attribute [local simp] Matrix.cons_val_two
set_option maxHeartbeats 1000000

class Data where
  γ : ℝ
  risk : 2 < γ
  e : I → Shock → ℝ
  d : Shock → ℝ
  taste : I → Shock → ℝ
  epos : ∀ h s, 0 < e h s
  dpos : ∀ s, 0 < d s
  tpos : ∀ h s, 0 < taste h s

structure Root where
  κ : ℝ
  ε : ℝ
  pos : 0 < κ
  low : 0 < ε
  high : ε < 1

variable [P : Data]

def e (i : Bool) (h t : I) := P.e h (stage i t)
def d (i : Bool) (t : I) := P.d (stage i t)
def supply (i : Bool) (t : I) := ∑ h, (e i h t + d i t / 3)
def alpha (i : Bool) (h t : I) := P.taste h (stage i t) / (if t = 0 then 4 else 8)

lemma risk_pos : 0 < P.γ := lt_trans (by norm_num) P.risk
lemma e_pos (i : Bool) (h t : I) : 0 < e i h t := P.epos _ _
lemma supply_stage (i : Bool) (t : I) :
    ∑ h, (e i h t + d i t / 3) = supply i t := rfl

/-- The three dates 0, 1, 2 are bᵢ, the common shock, and the lumped tail. -/
def base (i : Bool) : FiniteEconomy I I where
  households_nonempty := inferInstance
  tree := chain
  gamma := fun _ => P.γ
  gamma_pos := fun _ => risk_pos
  a := alpha i
  a_pos := fun h t => div_pos (P.tpos _ _) (by split <;> norm_num)
  floor := e i
  floor_nonneg := fun h t => (e_pos i h t).le
  resources := supply i
  slack_pos := by
    intro t
    rw [← supply_stage, Finset.sum_add_distrib]
    have h : 0 < ∑ _h : I, d i t / 3 :=
      Finset.sum_pos (fun _ _ => div_pos (P.dpos _) (by norm_num)) Finset.univ_nonempty
    linarith
  mu := 1
  mu_pos := fun _ => one_pos

def inner (i : Bool) (l : Triple) (hl : ∀ h, 0 < l h) :=
  withMu (base i) ⟨fun h => (l h)⁻¹, fun h => inv_pos.mpr (hl h)⟩

def Clears (i : Bool) (l : Triple) (b : BranchResult) : Prop :=
  ∃ hl, IsFiniteClearing (inner i l hl) b.1 b.2

def net (z : Bool → BranchResult) (h : I) : ℝ :=
  ∑ i : Bool, ∑ t : I, (z i).1 t * ((z i).2 h t - (e i h t + d i t / 3))

def floor (r : Root) (h : I) (s : Shock) := if s = 0 then r.ε else P.e h s
def pledge (r : Root) (_h : I) (s : Shock) := if s = 0 then 1 - r.ε else P.d s / 3
def taste (r : Root) (h : I) (s : Shock) := if s = 0 then r.κ else P.taste h s

lemma pledge_pos (r : Root) (h : I) (s : Shock) : 0 < pledge r h s := by
  unfold pledge
  split
  · exact sub_pos.mpr r.high
  · exact div_pos (P.dpos _) (by norm_num)

/-- Auxiliary value used only to reuse the fixed transition matrix and
event tree of the supplied project. No endowments or tastes are taken from it. -/
private def dummy : RootData := ⟨1,0,one_pos,by simp [originalEndow]⟩

def econ (r : Root) : Economy I Shock where
  beta := 1/2
  beta_pos := by norm_num
  beta_lt_one := by norm_num
  gamma := fun _ => P.γ
  gamma_pos := fun _ => risk_pos
  taste := taste r
  taste_pos := by intro h s; unfold taste; split; exact r.pos; exact P.tpos _ _
  floor := floor r
  floor_pos := by intro h s; unfold floor; split; exact r.low; exact P.epos _ _
  pledgeable := pledge r
  pledgeable_nonneg := fun h s => (pledge_pos r h s).le
  pledgeable_sum_pos := fun s =>
    Finset.sum_pos (fun h _ => pledge_pos r h s) Finset.univ_nonempty
  transition := prob
  transition_nonneg := (Branch.economy dummy).transition_nonneg
  transition_sum := (Branch.economy dummy).transition_sum

def events (r : Root) : EventTree (econ r) Node where
  toRootedTree := arbo
  shock := which
  probability := chance
  probability_pos := (Branch.tree dummy).probability_pos
  probability_root := rfl
  children := sons
  child_iff := sons_spec
  child_probability := (Branch.tree dummy).child_probability
  successor := (Branch.tree dummy).successor

variable (r : Root)
lemma ne_zero (i : Bool) (t : I) : stage i t ≠ 0 := by
  cases i <;> fin_cases t <;> decide
lemma floor_stage (h i t) :
    (econ r).floor h (stage i t) = e i h t := if_neg (ne_zero i t)
lemma pledge_stage (h i t) :
    (econ r).pledgeable h (stage i t) = d i t / 3 := if_neg (ne_zero i t)
lemma ω_stage (h i t) :
    (econ r).endowment h (stage i t) = e i h t + d i t / 3 := by
  rw [Economy.endowment,floor_stage,pledge_stage]
lemma ω_origin (h) : (econ r).endowment h 0 = 1 := by
  change r.ε + (1 - r.ε) = _
  ring
lemma E_stage (i t) : (econ r).resources (stage i t) = supply i t := by
  simp only [Economy.resources,ω_stage,supply_stage]
lemma E_origin : (econ r).resources 0 = 3 := by
  simp [Economy.resources,ω_origin,I]
lemma utility_path (h i n) :
    utilityWeight (econ r) (events r) h (path i n) =
      annuity n * (base i).a h (date n) := by
  change (1/2:ℝ)^arbo.depth (path i n) * chance (path i n) * taste r h (which (path i n)) = _
  rw [depth_path,chance_path,which_path,taste,if_neg (ne_zero _ _)]
  rcases n with _|_|n <;> simp [date,annuity,base,alpha,pow_add,Fin.ext_iff] <;> ring

def initial (z : Stream) : Triple := fun h => (nodeQ (econ r) (events r) z origin h)⁻¹
def W (i : Bool) (b : BranchResult) (h : I) :=
  ∑ t, b.1 t * (b.2 h t - e i h t)

lemma W_eq (i : Bool) (b : BranchResult) (h : I) :
    W i b h = finiteWealth (base i) h b.1 (b.2 h) 0 := by
  simp [finiteWealth,W,base,ancestor]

end MarkovEquilibrium.Revision.Branches
