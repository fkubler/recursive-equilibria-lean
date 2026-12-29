import MarkovEquilibrium.Revision.FloorRobust

/-! The strict endpoint signs (47) persist on a neighborhood, even if
the flow cap initially coincides with the supremum of the flow. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Floor
open Model TwoPath Filter Set Real
open scoped Topology
variable {X S : Type*} [TopologicalSpace X] [Fintype S]

def flow (M : Economy Bool S) (i : Bool) (s : S) (k : ℝ) :=
  m M i s k * (c M i s k - M.floor i s)

/-- The cap may be any upper bound, including the least one in Step 2. -/
def Endpoint (M : Economy Bool S) (i : Bool) (k : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ (∀ s x, flow M i s x ≤ (1-M.beta)*B) ∧
    ∀ s, flow M i s k + M.beta*B < 0

variable (M : Economy Bool S) (i : Bool) (s : S)

def amount (u : ℝ) := max (M.floor i s) (u*M.resources s)

lemma amount_pos (u : ℝ) : 0 < amount M i s u :=
  (M.floor_pos i s).trans_le (le_max_left _ _)

/-- Writing the positive part of the surplus on a fixed compact interval. -/
def gain (u : ℝ) := M.taste i s * (amount M i s u)^(-M.gamma i) *
  (amount M i s u - M.floor i s)

lemma amount_lt {u : ℝ} (hu : u < 1) : amount M i s u < M.resources s := by
  refine max_lt ?_ (mul_lt_of_lt_one_left (show 0 < M.resources s from (econ M).hE s) hu)
  have e : M.floor false s + M.floor true s < M.resources s := (econ M).slack s
  cases i <;> linarith [M.floor_pos true s, M.floor_pos false s]

lemma gain_realized {u : ℝ} (hu : u < 1) : ∃ x, gain M i s u = flow M i s x := by
  have ha := amount_lt M i s hu
  have hp := amount_pos M i s u
  let d := econ M
  have hh : ∃ x, c M i s x = amount M i s u := by
    cases i
    · exact ⟨_,d.c_κ s ⟨hp,ha⟩⟩
    · let t := amount M true s u
      have h : d.E s - t ∈ Ioo 0 (d.E s) := ⟨sub_pos.mpr ha,sub_lt_self _ hp⟩
      refine ⟨d.κ s (d.E s-t),?_⟩
      change d.E s - d.c₁ s (d.κ s (d.E s-t)) = t
      rw [d.c_κ s h,sub_sub_cancel]
  obtain ⟨x,hx⟩ := hh
  exact ⟨x,by rw [flow,m,hx,gain]⟩

lemma flow_le_gain (x : ℝ) : ∃ u ∈ Icc (0:ℝ) 1, flow M i s x ≤ gain M i s u := by
  have hp := c_pos M i s x
  have hw : 0 < M.resources s := (econ M).hE s
  have h : c M i s x ≤ M.resources s := by
    rw [← c_sum M s x]
    exact Finset.single_le_sum (fun j _ => (c_pos M j s x).le) (Finset.mem_univ i)
  refine ⟨c M i s x / M.resources s,⟨(div_pos hp hw).le,(div_le_one hw).mpr h⟩,?_⟩
  rw [gain, amount, div_mul_cancel₀ _ hw.ne']
  rcases le_total (c M i s x) (M.floor i s) with e|e
  · rw [max_eq_left e,sub_self,mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (m_pos M i s x).le (sub_nonpos.mpr e)
  rw [max_eq_right e]
  exact le_rfl

lemma gain_bound {B : ℝ} (hb : ∀ x, flow M i s x ≤ B) :
    ∀ u ∈ Icc (0:ℝ) 1, gain M i s u ≤ B := by
  have ca : Continuous (amount M i s) :=
    continuous_const.max (continuous_id.mul continuous_const)
  have cg : Continuous (gain M i s) :=
    (continuous_const.mul (ca.rpow_const (fun u => Or.inl (amount_pos M i s u).ne'))).mul
      (ca.sub continuous_const)
  change Icc (0:ℝ) 1 ⊆ {u | gain M i s u ≤ B}
  rw [← closure_Ico zero_ne_one]
  apply closure_minimal _ (isClosed_le cg continuous_const)
  intro u hu
  obtain ⟨x,hx⟩ := gain_realized M i s hu.2
  exact hx.trans_le (hb x)

variable {D : X → Economy Bool S} (h : ContinuousData D)
include h

theorem joint_gain :
    Continuous (fun z : X × ℝ => gain (D z.1) i s z.2) := by
  have ca : Continuous (fun z : X × ℝ => amount (D z.1) i s z.2) :=
    ((h.floor i s).comp continuous_fst).max
      (continuous_snd.mul ((resources h s).comp continuous_fst))
  exact (((h.taste i s).comp continuous_fst).mul (ca.rpow
    ((h.gamma i).comp continuous_fst).neg (fun z => Or.inl (amount_pos _ i s z.2).ne'))).mul
      (ca.sub ((h.floor i s).comp continuous_fst))

theorem continuous_flow (k : ℝ) :
    Continuous (fun x => flow (D x) i s k) := by
  have ca : Continuous (fun x => c (D x) i s k) := by
    cases i
    · exact (joint₁ h s).comp (continuous_id.prodMk continuous_const)
    · exact (joint₂ h s).comp (continuous_id.prodMk continuous_const)
  exact ((h.taste i s).mul (ca.rpow (h.gamma i).neg
    (fun x => Or.inl (c_pos (D x) i s k).ne'))).mul (ca.sub (h.floor i s))

variable (cb : Continuous (fun x => (D x).beta))
include cb

lemma flow_cap_stable {x : X} {B A : ℝ} (hA : B < A)
    (hb : ∀ v, flow (D x) i s v ≤ (1-(D x).beta)*B) :
    ∀ᶠ y in 𝓝 x, ∀ v, flow (D y) i s v ≤ (1-(D y).beta)*A := by
  have hh : ∀ᶠ y in 𝓝 x, ∀ u ∈ Icc (0:ℝ) 1, gain (D y) i s u < (1-(D y).beta)*A := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u hu
    exact (isOpen_lt (joint_gain i s h)
      ((continuous_const.sub (cb.comp continuous_fst)).mul continuous_const)).eventually_mem
      (x := (x,u)) ((gain_bound _ _ _ hb u hu).trans_lt
        (mul_lt_mul_of_pos_left hA (sub_pos.mpr (D x).beta_lt_one)))
  filter_upwards [hh] with y hy v
  obtain ⟨u,hu,le⟩ := flow_le_gain (D y) i s v
  exact le.trans (hy u hu).le

theorem endpoint_open (k : ℝ) : IsOpen {x | Endpoint (D x) i k} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨B,nn,cap,neg⟩
  have ha : ∀ᶠ A in 𝓝 B, ∀ s, flow (D x) i s k + (D x).beta*A < 0 := by
    apply eventually_all.mpr
    intro t
    exact (isOpen_lt (continuous_const.add (continuous_const.mul continuous_id))
      continuous_const).eventually_mem (x := B) (neg t)
  obtain ⟨A,ba,hA⟩ := ((show ∀ᶠ A in 𝓝[>] B, B < A from self_mem_nhdsWithin).and
    (ha.filter_mono nhdsWithin_le_nhds)).exists
  have hc : ∀ᶠ y in 𝓝 x, ∀ s, ∀ v, flow (D y) i s v ≤ (1-(D y).beta)*A :=
    eventually_all.mpr fun t => flow_cap_stable i t h cb ba (cap t)
  have hn : ∀ᶠ y in 𝓝 x, ∀ s, flow (D y) i s k + (D y).beta*A < 0 := by
    apply eventually_all.mpr
    intro t
    exact (isOpen_lt ((continuous_flow i t h k).add (cb.mul continuous_const))
      continuous_const).eventually_mem (x := x) (hA t)
  filter_upwards [hc,hn] with y hy hn'
  exact ⟨A,nn.trans ba.le,hy,hn'⟩

end MarkovEquilibrium.Revision.Floor
