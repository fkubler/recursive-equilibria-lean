import MarkovEquilibrium.Revision.SharpData
import MarkovEquilibrium.Revision.BranchData
/-! Appendix B.4, Step 4. The shortfall taste parameters are chosen
with the same pledgeable endowment d at both initial and middle dates.
The zeros in the taste roots and endowments are replaced by ε. -/
noncomputable section
open Set Real Classical Filter
open scoped Topology
namespace MarkovEquilibrium.Revision.ThreeRoots.Setup
open Model Branch
attribute [local simp] Matrix.cons_val_two
set_option maxHeartbeats 2200000
variable {γ ι : ℝ} (q : Setup γ ι)

def short (i : Bool) := if i then q.S₁ else q.S₂
def J (i : Bool) := (1+q.d)*(q.short i)^(1/γ)/2
def tail := (1-q.θ)*q.Ω + q.θ*q.D
def owed := q.θ*(q.Ω-q.D)

include q in
lemma risk_pos : 0 < γ := lt_trans (by norm_num) q.risk
lemma short_pos (i : Bool) : 0 < q.short i := by cases i; exact q.p₂; exact q.p₁
lemma J_pos (i : Bool) : 0 < q.J i :=
  div_pos (mul_pos (add_pos one_pos q.dp) (rpow_pos_of_pos (q.short_pos i) _)) (by norm_num)
lemma tail_pos : 0 < q.tail := add_pos (mul_pos q.theta q.pos) (mul_pos q.θp q.Dp)
lemma owed_pos : 0 < q.owed := mul_pos q.θp (sub_pos.mpr q.dom)

def R (η ε : ℝ) (i : Bool) (h t : I) : ℝ :=
  ![![if i then q.J i else ε, q.J i, if i then ε else q.J i] h,
    ![ε,η,q.K] h, ![q.θ*q.Ω,η,(1-q.θ)*q.Ω] h] t
def e (ε : ℝ) (i : Bool) (h t : I) : ℝ :=
  ![![if i then ε else 1, ε, if i then 1 else ε] h,
    ![ε,1,ε] h, ![q.owed,ε,ε] h] t
def supply (t : I) := ![q.d,q.d,q.tail] t
def resources (ε : ℝ) (_i : Bool) (t : I) := ![1+q.d+2*ε,1+q.d+2*ε,q.Ω+2*ε] t

lemma R_pos {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (i : Bool) (h t : I) :
    0 < q.R η ε i h t := by
  have ht := mul_pos q.θp q.pos
  have ht' := mul_pos q.theta q.pos
  have hk := q.kp
  have hj := q.J_pos i
  fin_cases t <;> fin_cases h <;> simp [R, *] <;> split <;> assumption
lemma R_nn {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε) (i : Bool) (h t : I) :
    0 ≤ q.R η ε i h t := by
  have ht := (mul_pos q.θp q.pos).le
  have ht' := (mul_pos q.theta q.pos).le
  have hk := q.kp.le
  have hj := (q.J_pos i).le
  fin_cases t <;> fin_cases h <;> simp [R, *] <;> split <;> assumption
lemma e_pos {ε : ℝ} (hε : 0 < ε) (i : Bool) (h t : I) :
    0 < q.e ε i h t := by
  have ho := q.owed_pos
  fin_cases t <;> fin_cases h <;> simp [e, *] <;> split <;> simp [*]
lemma e_nn {ε : ℝ} (hε : 0 ≤ ε) (i : Bool) (h t : I) :
    0 ≤ q.e ε i h t := by
  have ho := q.owed_pos.le
  fin_cases t <;> fin_cases h <;> simp [e, *] <;> split <;> simp [*]
lemma supply_pos (t : I) : 0 < q.supply t := by
  fin_cases t
  · exact q.dp
  · exact q.dp
  · exact q.tail_pos
lemma resources_pos {ε : ℝ} (hε : 0 ≤ ε) (i : Bool) (t : I) : 0 < q.resources ε i t := by
  have ho := q.pos
  have hd := q.dp
  fin_cases t <;> simp only [resources] <;> norm_num <;> positivity

def byStage (v : Bool → I → ℝ) (s : Shock) :=
  ![1,v true 0,v false 0,v true 1,v true 2] s

lemma byStage_pos {v : Bool → I → ℝ} (h : ∀ i t, 0 < v i t) (s : Shock) :
    0 < byStage v s := by
  fin_cases s
  · exact one_pos
  · exact h _ _
  · exact h _ _
  · exact h _ _
  · exact h _ _

def perturb (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) : Branches.Data where
  γ := γ
  risk := q.risk
  e := fun h => byStage (fun i t => q.e ε i h t)
  d := byStage (fun _ t => q.supply t)
  taste := fun h => byStage (fun i t => q.R η ε i h t ^ γ * (if t = 0 then 4 else 8))
  epos := fun h => byStage_pos (fun i t => q.e_pos hε _ _ _)
  dpos := byStage_pos (fun _ t => q.supply_pos _)
  tpos := fun h => byStage_pos (fun i t => mul_pos
    (rpow_pos_of_pos (q.R_pos hη hε i h t) _) (by split <;> norm_num))

variable {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)

def M (i : Bool) := @Branches.base (q.perturb η ε hη hε) i

lemma floor_eq (i : Bool) (h t : I) : (q.M hη hε i).floor h t = q.e ε i h t := by
  cases i <;> fin_cases t <;> rfl
lemma d_eq (i : Bool) (t : I) : @Branches.d (q.perturb η ε hη hε) i t = q.supply t := by
  cases i <;> fin_cases t <;> rfl
lemma a_eq (i : Bool) (h t : I) : (q.M hη hε i).a h t = q.R η ε i h t ^ γ := by
  change @Branches.alpha (q.perturb η ε hη hε) i h t = _
  unfold Branches.alpha
  rw [show (q.perturb η ε hη hε).taste h (stage i t) =
    q.R η ε i h t ^ γ * (if t = 0 then 4 else 8) by cases i <;> fin_cases t <;> rfl]
  exact mul_div_cancel_right₀ _ (by split <;> norm_num)

lemma sum_resources (ε : ℝ) (i : Bool) (t : I) :
    ∑ h, q.e ε i h t + q.supply t = q.resources ε i t := by
  cases i <;> fin_cases t <;> simp [I,Fin.sum_univ_succ,e,tail,owed,resources,supply] <;> ring

lemma resources_eq (i : Bool) (t : I) : (q.M hη hε i).resources t = q.resources ε i t := by
  change (∑ h, ((q.M hη hε i).floor h t + @Branches.d (q.perturb η ε hη hε) i t / 3)) = _
  simp only [Finset.sum_add_distrib,q.floor_eq,q.d_eq,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,I,nsmul_eq_mul,Nat.cast_ofNat]
  convert q.sum_resources ε i t using 1
  ring

lemma share_zero (i : Bool) (t : I) : ι * q.resources 0 i t < q.supply t := by
  have h := (lt_div_iff₀ (add_pos one_pos q.dp)).mp q.share
  have hd := mul_pos q.θp q.Dp
  have hl := mul_lt_mul_of_pos_right q.small q.pos
  fin_cases t <;> simp [resources,supply,tail] <;> linarith

lemma cR (η : ℝ) (i : Bool) (h t : I) : Continuous (fun ε => q.R η ε i h t) := by
  cases i <;> fin_cases h <;> fin_cases t <;> simp [R] <;> fun_prop
lemma ce (i : Bool) (h t : I) : Continuous (fun ε => q.e ε i h t) := by
  cases i <;> fin_cases h <;> fin_cases t <;> simp [e] <;> fun_prop
lemma cω (i : Bool) (t : I) : Continuous (fun ε => q.resources ε i t) := by
  fin_cases t <;> simp [resources] <;> fun_prop

lemma share_near (hη : 0 < η) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ hε : 0 < ε, ∀ i t,
    ι < @Branches.d (q.perturb η ε hη hε) i t / @Branches.supply (q.perturb η ε hη hε) i t := by
  have he : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i t, ι * q.resources ε i t < q.supply t :=
    eventually_all.mpr fun i => eventually_all.mpr fun t =>
      (continuous_const.mul (q.cω i t)).continuousAt.eventually
        (Iio_mem_nhds (q.share_zero i t))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with ε h hε i t
  rw [q.d_eq,show @Branches.supply (q.perturb η ε hη hε) i t =
    q.resources ε i t from q.resources_eq hη hε i t]
  exact (lt_div_iff₀ (q.resources_pos hε.le i t)).mpr (h i t)

end MarkovEquilibrium.Revision.ThreeRoots.Setup
