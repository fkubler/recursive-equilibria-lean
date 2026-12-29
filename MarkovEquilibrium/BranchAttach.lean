import MarkovEquilibrium.BranchTree

/-!
# Attachment to the infinite economy

The two post-root annuities have exactly the lumped present values. The
calibration vector is computed from post-root net purchases, with the equal
division of pledgeable endowment in the manuscript.
-/

noncomputable section
namespace MarkovEquilibrium.Branch
open Model Compatibility
open scoped BigOperators
attribute [local simp] Matrix.cons_val_two
set_option maxHeartbeats 1000000

structure Pair where
  y : Bool → ℝ
  strict : ∀ i, StrictContinuation (y i)
  selector : ∀ i, SelectorSlack i (y i)
  different : consA (y true) ≠ consA (y false)

theorem pair_exists : Nonempty Pair := by
  obtain ⟨h,l,_,_,_,_,sh,sl,h₁,h₂,ha,la⟩ := certified_selection
  exact ⟨⟨fun i => if i then h else l, by rintro (_|_); exact sl; exact sh,
    by rintro (_|_); exact h₂; exact h₁, (lt_trans ha la).ne⟩⟩

def stream (a : ℝ) (b : Bool → Triple) : Node → ℝ
  | .inl _ => a
  | .inr (.inl n) => b true (date n)
  | .inr (.inr n) => b false (date n)

def ann : Node → ℝ
  | .inl _ => 1
  | .inr (.inl n) | .inr (.inr n) => annuity n

def attach (r : RootData) (z : Pair) : AllocationPrices I Node where
  price := fun n => ann n * stream r.κ (fun i => prices i (z.y i)) n
  consumption := fun h => stream 1 (fun i => consumption i (z.y i) h)

def divd (i : Bool) : Triple := ![if i then d1 else d2,dn,dt]

theorem annuity_pos (n : ℕ) : 0 < annuity n := by
  rcases n with _|_|n <;> simp [annuity]

theorem stream_path (a : ℝ) (b : Bool → Triple) (i n) :
    stream a b (path i n) = b i (date n) := by cases i <;> rfl

variable (r : RootData) (z : Pair)

theorem p_path (i n) :
    (attach r z).price (path i n) = annuity n * prices i (z.y i) (date n) := by
  cases i <;> rfl

theorem p_origin : (attach r z).price origin = r.κ := one_mul _

theorem c_path (h i n) :
    (attach r z).consumption h (path i n) = consumption i (z.y i) h (date n) := by
  cases i <;> rfl

theorem c_origin (h) : (attach r z).consumption h origin = 1 := rfl

theorem e_stage (h i t) :
    (economy r).floor h (stage i t) = endow i h t := by
  cases i <;> fin_cases t <;> rfl

theorem f_stage (h i t) :
    (economy r).pledgeable h (stage i t) = divd i t / 3 := by
  cases i <;> fin_cases t <;> rfl

theorem ω_stage (h i t) :
    (economy r).endowment h (stage i t) = endow i h t + divd i t / 3 := by
  rw [Economy.endowment, e_stage, f_stage]

theorem ω_origin (h) :
    (economy r).endowment h 0 = originalEndow r.κ r.s h := by
  change originalEndow r.κ r.s h / 2 + originalEndow r.κ r.s h / 2 = _
  ring

theorem supply_stage (i t) :
    ∑ h, (endow i h t + divd i t / 3) = supply i t := by
  cases i <;> fin_cases t <;>
    simp [Fin.sum_univ_succ,endow,divd,supply,E1,E2,En,Et] <;> ring

theorem E_stage (i t) : (economy r).resources (stage i t) = supply i t := by
  simp only [Economy.resources, ω_stage, supply_stage]

theorem E_origin (h : ∑ j, r.s j = 0) : (economy r).resources 0 = 3 := by
  simp only [Economy.resources,ω_origin,originalEndow,Finset.sum_add_distrib,
    ← Finset.sum_div,h]
  simp [Fin.sum_univ_succ]

theorem price_pos (n) : 0 < (attach r z).price n := by
  induction n using casesNode with
  | o => rw [p_origin]; exact r.pos
  | p i n =>
    rw [p_path]
    exact mul_pos (annuity_pos _) (pow_pos (xs_pos (z.strict i) i _) _)

theorem consumption_pos (h n) : 0 < (attach r z).consumption h n := by
  induction n using casesNode with
  | o => exact zero_lt_one
  | p i n =>
    rw [c_path]
    exact allocation_pos (z.strict i) i h _

theorem full_clearing (hs : ∑ j, r.s j = 0) (n) :
    ∑ h, (attach r z).consumption h n = (economy r).resources ((tree r).shock n) := by
  change _ = (economy r).resources (which n)
  induction n using casesNode with
  | o =>
    change _ = (economy r).resources 0
    rw [E_origin _ hs]
    simp [c_origin,Fin.sum_univ_succ]
  | p i n =>
    rw [which_path,E_stage]
    simp only [c_path]
    exact clearing (z.strict i) i _

theorem finite_pv :
    Summable (fun n => (attach r z).price n * (economy r).resources ((tree r).shock n)) := by
  refine (pv_sum _ (fun i t => prices i (z.y i) t * supply i t) ?_).summable
  intro i n
  change (attach r z).price (path i n) * (economy r).resources (which (path i n)) = _
  rw [which_path,E_stage,p_path,mul_assoc]

def post (i : Bool) (h t : I) :=
  prices i (z.y i) t * (consumption i (z.y i) h t - (endow i h t + divd i t / 3))

def Ystar (h : I) := (∑ t, post z true h t) + (∑ t, post z false h t)

theorem post_sum (i : Bool) (t : I) : ∑ h, post z i h t = 0 := by
  simp only [post, ← Finset.mul_sum, Finset.sum_sub_distrib,supply_stage,
    clearing (z.strict i) i t]
  change prices i (z.y i) t * (supply i t - supply i t) = _
  ring

theorem Ystar_sum : ∑ h, Ystar z h = 0 := by
  unfold Ystar
  rw [Finset.sum_add_distrib,Finset.sum_comm,Finset.sum_comm (f := post z false)]
  simp [post_sum]

theorem budgets (cal : r.s = Ystar z) (h : I) :
    ∑' n, (attach r z).price n * ((attach r z).consumption h n -
      (economy r).endowment h ((tree r).shock n)) = 0 := by
  let g := fun n => (attach r z).price n *
    ((attach r z).consumption h n - (economy r).endowment h (which n))
  have hs : HasSum g (g origin + Ystar z h) := by
    apply pv_sum g (fun i t => post z i h t)
    intro i n
    unfold g post
    rw [p_path,c_path,which_path,ω_stage,mul_assoc]
  change ∑' n, g n = 0
  rw [hs.tsum_eq]
  change (attach r z).price origin * (1 - (economy r).endowment h 0) + Ystar z h = 0
  rw [p_origin,ω_origin,originalEndow,cal]
  field_simp [r.pos.ne']
  ring

theorem uw_path (h i n) :
    utilityWeight (economy r) (tree r) h (path i n) =
      annuity n * (market i).a h (date n) := by
  change (1/2:ℝ)^arbo.depth (path i n) * chance (path i n) * θ r h (which (path i n)) = _
  rw [depth_path,chance_path,which_path]
  cases i <;> rcases n with _|_|n <;>
    simp [θ,stage,date,annuity,market,α,coef,pow_add] <;> ring

theorem q_path (h i n) :
    nodeQ (economy r) (tree r) (attach r z) (path i n) h =
      μ h / power (z.y i) h (date n)^3 := by
  unfold nodeQ
  rw [p_path,c_path,uw_path]
  apply (div_eq_iff (mul_pos (annuity_pos n) (pow_pos (xs_pos (z.strict i) i _) _)).ne').mpr
  rw [mul_assoc]
  have hs := stationarity (z.strict i) i h (date n)
  rw [effective] at hs
  change annuity n * ((market i).a h (date n) * Real.rpow
    (consumption i (z.y i) h (date n)) (-(market i).gamma h)) = _
  rw [hs]
  unfold prices
  ring

theorem q_origin (h) :
    nodeQ (economy r) (tree r) (attach r z) origin h = μ h := by
  unfold nodeQ
  rw [p_origin,c_origin]
  change ((1/2:ℝ)^0 * 1 * (r.κ * μ h)) * (1:ℝ)^(-(3:ℝ)) / r.κ = _
  rw [Real.one_rpow]
  field_simp [r.pos.ne']

end MarkovEquilibrium.Branch

