import MarkovEquilibrium.BranchWitness
import MarkovEquilibrium.Sufficiency
import MarkovEquilibrium.Absorbing

/-!
# The infinite event tree and primitive data in Sections 6.2–6.4

Shocks 0,1,2,3,4 correspond to r,b₁,b₂,s₀,s₁. Nodes consist of a root and
two disjoint copies of the natural numbers. The root perturbation s is
arbitrary subject to positivity. Calibration is imposed in BranchCalibrated.
-/

noncomputable section
namespace MarkovEquilibrium.Branch
open Model Compatibility
open scoped BigOperators
attribute [local simp] Matrix.cons_val_two
set_option maxHeartbeats 1000000

abbrev Shock := Fin 5
abbrev Node := Unit ⊕ (ℕ ⊕ ℕ)
def origin : Node := .inl ()
def path (i : Bool) (m : ℕ) : Node := .inr (if i then .inl m else .inr m)
def date : ℕ → I
  | 0 => 0
  | 1 => 1
  | _+2 => 2

def annuity : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | m+2 => (1/2)^m * (1/2)

def stage (i : Bool) (t : I) : Shock := ![if i then 1 else 2,3,4] t
def which : Node → Shock
  | .inl _ => 0
  | .inr (.inl m) => stage true (date m)
  | .inr (.inr m) => stage false (date m)

def nextState (s : Shock) : Shock := if s = 1 ∨ s = 2 then 3 else 4
def prob (s t : Shock) : ℝ :=
  if s = 0 then (if t = 1 ∨ t = 2 then 1/2 else 0)
  else if t = nextState s then 1 else 0

def originalEndow (κ : ℝ) (s : Triple) (h : I) : ℝ := 1 + s h / κ

structure RootData where
  κ : ℝ
  s : Triple
  pos : 0 < κ
  good : ∀ h, 0 < originalEndow κ s h

def floors (r : RootData) (h : I) : Shock → ℝ :=
  ![originalEndow r.κ r.s h / 2, endow true h 0, endow false h 0,
    endow true h 1, endow true h 2]

def f (r : RootData) (h : I) : Shock → ℝ :=
  ![originalEndow r.κ r.s h / 2, d1/3, d2/3, dn/3, dt/3]

def α (i : Bool) (h t : I) : ℝ := (coef i h t)^3 * μ h
def θ (r : RootData) (h : I) : Shock → ℝ :=
  ![r.κ * μ h, 4*α true h 0, 4*α false h 0, 8*α true h 1, 8*α true h 2]

theorem αpos (i : Bool) (h t : I) : 0 < α i h t := (market i).a_pos h t

theorem f_pos (r : RootData) (h : I) (s : Shock) : 0 < f r h s := by
  have h0 := r.good h
  fin_cases s <;> norm_num [f,d1,d2,dn,dt]
  positivity

def economy (r : RootData) : Economy I Shock where
  beta := 1/2
  beta_pos := by norm_num
  beta_lt_one := by norm_num
  gamma := fun _ => 3
  gamma_pos := by intro; norm_num
  taste := θ r
  taste_pos := by
    intro h s
    have a := r.pos
    have b := μpos h
    have c := αpos true h 0
    have d := αpos false h 0
    have g := αpos true h 1
    have k := αpos true h 2
    fin_cases s <;> norm_num [θ] <;> positivity
  floor := floors r
  floor_pos := by
    intro h s
    fin_cases s
    · exact half_pos (r.good h)
    all_goals fin_cases h <;>
      norm_num [floors,endow,eA1,eB1,eC1,eA2,eB2,eC2,eAn,eBn,eCn,eAt,eBt,eCt]
  pledgeable := f r
  pledgeable_nonneg := fun h s => (f_pos r h s).le
  pledgeable_sum_pos := fun s =>
    Finset.sum_pos (fun h _ => f_pos r h s) Finset.univ_nonempty
  transition := prob
  transition_nonneg := by intro s t; unfold prob; split_ifs <;> norm_num
  transition_sum := by
    intro s
    by_cases hs : s = 0
    · subst s
      norm_num [prob,Fin.sum_univ_succ, show (0:Shock) ≠ 2 by decide, show (Fin.succ 2:Shock) ≠ 1 by decide, show (Fin.succ 2:Shock) ≠ 2 by decide, show (Fin.succ (Fin.succ 2):Shock) ≠ 1 by decide, show (Fin.succ (Fin.succ 2):Shock) ≠ 2 by decide]
    · simp [prob,hs]

def arbo : RootedTree Node where
  root := origin
  parent := fun n => match n with
    | .inl _ | .inr (.inl 0) | .inr (.inr 0) => origin
    | .inr (.inl (m+1)) => path true m
    | .inr (.inr (m+1)) => path false m
  depth := fun n => match n with
    | .inl _ => 0
    | .inr (.inl m) | .inr (.inr m) => m+1
  parent_root := rfl
  depth_root := rfl
  depth_eq_zero := by
    rintro (u|m|m) he
    · rfl
    all_goals exact (Nat.succ_ne_zero _ he).elim
  depth_parent := by
    rintro (u|m|m) he
    · exact (he rfl).elim
    all_goals cases m <;> rfl

def chance : Node → ℝ
  | .inl _ => 1
  | .inr _ => 1/2

def sons : Node → Finset Node
  | .inl _ => {path true 0, path false 0}
  | .inr (.inl m) => {path true (m+1)}
  | .inr (.inr m) => {path false (m+1)}

theorem casesNode {P : Node → Prop} (o : P origin) (p : ∀ i m, P (path i m)) (n : Node) :
    P n := by
  rcases n with u|m|m
  · exact o
  · exact p true m
  · exact p false m

@[simp] theorem path_inj {i j : Bool} {m n : ℕ} :
    path i m = path j n ↔ i = j ∧ m = n := by cases i <;> cases j <;> simp [path]
@[simp] theorem path_ne (i m) : path i m ≠ origin := by simp [path,origin]
@[simp] theorem sons_path (i m) : sons (path i m) = {path i (m+1)} := by cases i <;> rfl
@[simp] theorem which_path (i m) : which (path i m) = stage i (date m) := by cases i <;> rfl
@[simp] theorem chance_path (i m) : chance (path i m) = 1/2 := rfl
@[simp] theorem parent_start (i) : arbo.parent (path i 0) = origin := by cases i <;> rfl
@[simp] theorem parent_path (i m) : arbo.parent (path i (m+1)) = path i m := by cases i <;> rfl
@[simp] theorem depth_path (i m) : arbo.depth (path i m) = m+1 := by cases i <;> rfl

theorem step_ne (i m) : which (path i m) ≠ 0 := by
  rw [which_path]
  generalize date m = t
  cases i <;> fin_cases t <;> decide

theorem step (i m) : which (path i (m+1)) = nextState (which (path i m)) := by
  rw [which_path,which_path]
  cases i <;> rcases m with _|_|m <;> rfl

theorem sons_spec (n m : Node) : m ∈ sons n ↔ m ≠ origin ∧ arbo.parent m = n := by
  induction n using casesNode with
  | o =>
    change m ∈ ({path true 0,path false 0} : Finset Node) ↔ _
    induction m using casesNode with
    | o => simp [origin,path]
    | p i k => cases i <;> cases k <;> simp
  | p i k =>
    induction m using casesNode with
    | o => rw [sons_path]; simp [origin,path]
    | p j l => cases l <;> simp [@eq_comm _ origin]

def tree (r : RootData) : EventTree (economy r) Node where
  toRootedTree := arbo
  shock := which
  probability := chance
  probability_pos := by rintro (u|m|m) <;> norm_num [chance]
  probability_root := rfl
  children := sons
  child_iff := sons_spec
  child_probability := by
    intro n m
    change m ∈ sons n → chance m = chance n * prob (which n) (which m)
    induction n using casesNode with
    | o =>
      change m ∈ ({path true 0,path false 0} : Finset Node) → _
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl|rfl) <;> norm_num [origin,prob,which,chance,stage,date,path]
    | p i k =>
      rw [sons_path, Finset.mem_singleton]
      rintro rfl
      rw [prob,if_neg (step_ne i k),if_pos (step i k),mul_one,chance_path,chance_path]
  successor := by
    intro n s
    change 0 < prob (which n) s → ∃! m, m ∈ sons n ∧ which m = s
    induction n using casesNode with
    | o =>
      change 0 < prob 0 s → ∃! m, m ∈ ({path true 0,path false 0} : Finset Node) ∧ which m = s
      intro hs
      have h : s = 1 ∨ s = 2 := by
        apply Classical.byContradiction
        intro he
        simp [prob,he] at hs
      obtain h|h := h
      · subst s
        refine ⟨path true 0, ⟨Finset.mem_insert_self _ _, rfl⟩, ?_⟩
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with ⟨rfl|rfl,he⟩
        · rfl
        · exact False.elim ((show (2:Shock) ≠ 1 by decide) he)
      · subst s
        refine ⟨path false 0, ⟨by simp, rfl⟩, ?_⟩
        intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with ⟨rfl|rfl,he⟩
        · exact False.elim ((show (1:Shock) ≠ 2 by decide) he)
        · rfl
    | p i k =>
      intro hs
      have e : s = nextState (which (path i k)) := by
        apply Classical.byContradiction
        intro he
        rw [prob,if_neg (step_ne i k),if_neg he] at hs
        exact lt_irrefl _ hs
      rw [sons_path]
      exact ⟨path i (k+1), ⟨Finset.mem_singleton_self _, (step i k).trans e.symm⟩,
        fun m hm => Finset.mem_singleton.mp hm.1⟩

theorem ancestor_path (i j : Bool) (m n : ℕ) :
    arbo.Ancestor (path i m) (path j n) ↔ i = j ∧ m ≤ n := by
  induction n with
  | zero =>
    rw [ancestor_edge arbo (path_ne j 0),parent_start,show origin = arbo.root from rfl,ancestor_root_iff]
    simp [show arbo.root = origin from rfl]
  | succ n ih =>
    rw [ancestor_edge arbo (path_ne j (n+1)),parent_path,ih,path_inj]
    by_cases e : i = j
    · simp [e]; omega
    · simp [e]

theorem pv_annuity (g : ℕ → ℝ) (b : Triple)
    (he : ∀ n, g n = annuity n * b (date n)) : HasSum g (∑ t, b t) := by
  rw [← hasSum_nat_add_iff' 2]
  have tail := Absorbing.geometric_budget_hasSum (β := (1:ℝ)/2) (by norm_num) (by norm_num) (b 2)
  convert tail using 1
  · funext n
    rw [he]
    simp [annuity,date]; ring
  · simp [Fin.sum_univ_succ,Finset.sum_range_succ,he,date,annuity]

theorem pv_sum (g : Node → ℝ) (b : Bool → Triple)
    (he : ∀ i n, g (path i n) = annuity n * b i (date n)) :
    HasSum g (g origin + ((∑ t, b true t) + (∑ t, b false t))) := by
  apply HasSum.sum
  · simpa [origin] using hasSum_fintype (g ∘ Sum.inl)
  · exact HasSum.sum (pv_annuity _ _ (he true)) (pv_annuity _ _ (he false))

end MarkovEquilibrium.Branch

