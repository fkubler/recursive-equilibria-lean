import MarkovEquilibrium.Revision.BranchData

/-!
# Lemma 8, with unnormalized prices

The proof of the finite first-order conditions adapts the readback argument
in GeneralReduction. In particular the inherited marginal values are those
of the actual equilibrium, whatever its price normalization.
-/
noncomputable section
namespace MarkovEquilibrium.Revision.Branches
open Model Continuation StationaryTail FinitePrimitives Branch
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable [P : Data]
variable {r : Root} {z w : Stream}
local notation "M" => (econ r)
local notation "T" => (events r)

theorem child_path (r : Root) (i : Bool) (n : ℕ) :
    (events r).children (path i n) = {path i (n+1)} := by cases i <;> rfl

theorem absorbed (r : Root) (i : Bool) (k : ℕ) :
    (econ r).transition ((events r).shock (path i (k+2))) ((events r).shock (path i (k+2))) = 1 := by
  change prob (which _) (which _) = _
  rw [which_path]
  change prob 4 4 = _
  rfl

theorem readback (hz : PaperCE.Equilibrium M T z) (i : Bool) (n : ℕ) :
    z.price (path i n) = annuity n * (readBranch z i).1 (date n) ∧
    ∀ h, z.consumption h (path i n) = (readBranch z i).2 h (date n) := by
  have hu := Restriction.ce_innerConfiguration M T ((PaperCE.equilibrium_iff M T).mp hz)
  rcases n with _|_|n
  · simp [readBranch,date,annuity]
  · simp [readBranch,date,annuity]
  · have ha := lemma5 hu (fun k => path i (k+2)) (absorbed r i 0)
      (fun k => by rw [child_path]; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]) n
    refine ⟨ha.2.1.trans ?_,fun h => ha.2.2.1 h⟩
    change (1/2:ℝ)^n * z.price (path i 2) =
      (1/2:ℝ)^n * (1/2) * (z.price (path i 2) / ((1/2)^0 * (1/2)))
    ring

theorem read_injective (hz : PaperCE.Equilibrium M T z) (hw : PaperCE.Equilibrium M T w)
    (pz : z.price origin = r.κ) (pw : w.price origin = r.κ)
    (hr : rootC z = rootC w) (hb : readBranch z = readBranch w) : z = w := by
  have p : z.price = w.price := by
    funext n
    refine casesNode (P := fun v => z.price v = w.price v) (pz.trans pw.symm) (fun i k => ?_) n
    dsimp only
    rw [(readback hz i k).1,(readback hw i k).1,hb]
  have c : z.consumption = w.consumption := by
    funext h n
    refine casesNode (P := fun v => z.consumption h v = w.consumption h v) (congrFun hr h) (fun i k => ?_) n
    dsimp only
    rw [(readback hz i k).2,(readback hw i k).2,hb]
  cases z; cases w; congr

lemma net_budget (hz : PaperCE.Equilibrium M T z) (h : I) :
    z.price origin * (rootC z h - 1) + net (readBranch z) h = 0 := by
  have hu := (PaperCE.equilibrium_iff M T).mp hz
  let g := fun n => z.price n * (z.consumption h n - (econ r).endowment h ((events r).shock n))
  let b := fun (i : Bool) (t : I) => (readBranch z i).1 t *
    ((readBranch z i).2 h t - (e i h t + d i t / 3))
  have hv := pv_sum g b (by
    intro i k
    change z.price _ * (z.consumption h _ - (econ r).endowment h (which _)) = _
    rw [(readback hz i k).1,(readback hz i k).2,which_path,ω_stage,mul_assoc])
  have he : (∑' n, g n) = 0 := by
    simp only [g,mul_sub]
    rw [((hu.2.2.2 h).1.2.1).tsum_sub ((hu.2.2.2 h).1.2.2.1),
      Compatibility.ce_budget_binding M T hu h,sub_self]
  rw [hv.tsum_eq] at he
  have ho : g origin = z.price origin * (rootC z h - 1) := by
    change z.price origin * (rootC z h - (econ r).endowment h 0) = _
    rw [ω_origin]
  rw [ho] at he
  change _ + (∑ i : Bool, ∑ t, b i t) = 0
  simpa [add_comm,add_left_comm,add_assoc] using he

lemma initial_pos (hz : PaperCE.Equilibrium M T z) (h : I) : 0 < initial r z h := by
  have hu := Restriction.ce_innerConfiguration M T ((PaperCE.equilibrium_iff M T).mp hz)
  exact inv_pos.mpr (PrimitiveBounds.inner_nodeQ_pos hu _ _)

lemma initial_eq (hz : PaperCE.Equilibrium M T z) (h : I) :
    initial r z h = z.price origin * (rootC z h)^P.γ / r.κ := by
  have hc : 0 < rootC z h := hz.consumption_pos h origin
  change (((1/2:ℝ)^0 * 1 * r.κ) * (rootC z h)^(-P.γ) / z.price origin)⁻¹ = _
  rw [Real.rpow_neg hc.le,inv_div]
  field_simp [(Real.rpow_pos_of_pos hc P.γ).ne',r.pos.ne']

theorem read_wealth (hz : PaperCE.Equilibrium M T z) (i : Bool) (h t : I) :
    finiteWealth (inner i (initial r z) (initial_pos hz)) h (readBranch z i).1 ((readBranch z i).2 h) t =
      infiniteWealth M T h z.price (z.consumption h) (path i t.val) := by
  let g := fun n => if arbo.Ancestor (path i t.val) n then
      z.price n * (z.consumption h n - (econ r).floor h (which n)) else 0
  let b := fun (j : Bool) (v : I) => if i = j ∧ t ≤ v then
    (readBranch z j).1 v * ((readBranch z j).2 h v - e j h v) else 0
  have hs := pv_sum g b (by
    intro j n
    unfold g b
    rw [ancestor_path,date_iff,(readback hz j n).1,(readback hz j n).2,which_path,floor_stage,mul_assoc]
    split <;> simp)
  have ho : g origin = 0 := by
    unfold g
    rw [if_neg]
    intro hh
    exact path_ne i t.val ((Compatibility.ancestor_root_iff arbo _).mp hh)
  change _ = ∑' n, g n
  rw [hs.tsum_eq,ho,zero_add]
  cases i <;> simp [b,finiteWealth,inner,withMu,base,ancestor]

lemma read_wealth_start (hz : PaperCE.Equilibrium M T z) (i : Bool) (h : I) :
    W i (readBranch z i) h =
      infiniteWealth M T h z.price (z.consumption h) (path i 0) :=
  (W_eq i (readBranch z i) h).trans (read_wealth hz i h 0)

def readNu (r : Root) (z : Stream) (i : Bool) : Plan :=
  fun h t => nodeQ (econ r) (events r) z (arbo.parent (path i t.val)) h -
    nodeQ (econ r) (events r) z (path i t.val) h

theorem read_effective (hz : PaperCE.Equilibrium M T z)
    (i : Bool) (h t : I) :
    effectiveQ (inner i (initial r z) (initial_pos hz)) (readNu r z i) h t =
      nodeQ M T z (path i t.val) h := by
  unfold effectiveQ
  change (nodeQ M T z origin h)⁻¹⁻¹ - (∑ v, if chain.Ancestor v t then readNu r z i h v else 0) = _
  rw [inv_inv]
  fin_cases t <;> norm_num [Fin.sum_univ_succ,ancestor,readNu,Fin.le_def,parent_start,parent_path]

theorem read_kkt (hz : PaperCE.Equilibrium M T z)
    (i : Bool) :
    FiniteKKT (inner i (initial r z) (initial_pos hz)) (readBranch z i).1 ((readBranch z i).2)
      (readNu r z i) := by
  have hu := Restriction.ce_innerConfiguration M T ((PaperCE.equilibrium_iff M T).mp hz)
  have hc (h t : I) : 0 < (readBranch z i).2 h t := hz.consumption_pos _ _
  have he (h t : I) : readNu r z i h t = incomingQ M T (nodeQ M T z origin)
      z h (path i t.val) - nodeQ M T z (path i t.val) h := by
    rw [incomingQ,if_neg (show path i t.val ≠ (events r).root from path_ne i t.val)]
    rfl
  refine ⟨fun t => div_pos (hz.positive _) (annuity_pos _),hc,
    fun h => ⟨fun t => (hc h t).le,fun t => ?_⟩,fun h t => ?_,fun h t => ?_,
    fun h t => ?_,fun h t => ?_⟩
  · rw [read_wealth hz]
    exact hu.wealth_nonneg _ _
  · rw [he]
    exact sub_nonneg.mpr (hu.multiplier_drop _ _)
  · rw [read_effective hz]
    exact PrimitiveBounds.inner_nodeQ_pos hu _ _
  · rw [read_effective hz,nodeQ,utility_path]
    have ht : date t.val = t := by fin_cases t <;> rfl
    rw [ht]
    change (base i).a h t * Real.rpow (z.consumption h (path i t.val)) (-P.γ) =
      z.price (path i t.val) / annuity t.val * (annuity t.val * (base i).a h t *
        Real.rpow (z.consumption h (path i t.val)) (-P.γ) / z.price (path i t.val))
    field_simp [(annuity_pos t.val).ne',(hz.positive (path i t.val)).ne']
    <;> ring
  · rw [he,read_wealth hz]
    exact hu.complementarity _ _


/-- Every equilibrium restricts to clearing of the two inner markets. -/
theorem lemma8_restriction (hz : PaperCE.Equilibrium M T z) (i : Bool) :
    Clears i (initial r z) (readBranch z i) := by
  have hk := read_kkt hz i
  refine ⟨initial_pos hz,hk.1,finiteKKT_isAuxiliaryDemand _ _ _ _ hk,fun t => ?_⟩
  have hc := hz.clears (path i t.val)
  change _ = (econ r).resources (which (path i t.val)) at hc
  rw [which_path,E_stage,show date t.val = t by fin_cases t <;> rfl] at hc
  exact hc

/-- With slack floors at both first dates the same weights enter the
common shock, even when those weights are computed on the infinite tree. -/
lemma inherited (hz : PaperCE.Equilibrium M T z) (i : Bool)
    (hs : ∀ h, 0 < W i (readBranch z i) h) :
    nodeQ M T z (path i 0) = nodeQ M T z origin := by
  have hu := Restriction.ce_innerConfiguration M T ((PaperCE.equilibrium_iff M T).mp hz)
  funext h
  have h0 : 0 < infiniteWealth M T h z.price (z.consumption h) (path i 0) := by
    exact (hs h).trans_eq (read_wealth_start hz i h)
  have he := (mul_eq_zero.mp (hu.complementarity h (path i 0))).resolve_right h0.ne'
  rw [incomingQ,if_neg (show path i 0 ≠ (events r).root from path_ne i 0)] at he
  change nodeQ M T z (arbo.parent (path i 0)) h - _ = 0 at he
  rw [parent_start] at he
  exact (sub_eq_zero.mp he).symm

def Collision (r : Root) (z : Stream) : Prop :=
  reducedState (econ r) (events r) z (path true 1) =
    reducedState (econ r) (events r) z (path false 1) ∧
  ∃ h, z.consumption h (path true 1) ≠ z.consumption h (path false 1)

/-- The second assertion of Lemma 8. The hypotheses specify the unique
solution at each incoming weight and the two tests on those solutions. -/
theorem lemma8_collision (hz : PaperCE.Equilibrium M T z)
    (b : Bool → BranchResult)
    (hu : ∀ i c, Clears i (initial r z) c ↔ c = b i)
    (hs : ∀ i h, 0 < W i (b i) h)
    (hd : ∃ h, (b true).2 h 1 ≠ (b false).2 h 1) : Collision r z := by
  have he : readBranch z = b := funext fun i => (hu i _).mp (lemma8_restriction hz i)
  subst b
  refine ⟨Prod.ext rfl ?_,hd⟩
  change normalizedInverse (nodeQ M T z (path true 0)) =
    normalizedInverse (nodeQ M T z (path false 0))
  rw [inherited hz true (hs true),inherited hz false (hs false)]

theorem lemma8 (hz : PaperCE.Equilibrium M T z) :
    (∀ i, Clears i (initial r z) (readBranch z i)) ∧
    (∀ b : Bool → BranchResult, (∀ i c, Clears i (initial r z) c ↔ c = b i) →
      (∀ i h, 0 < W i (b i) h) → (∃ h, (b true).2 h 1 ≠ (b false).2 h 1) →
      Collision r z) :=
  ⟨lemma8_restriction hz,lemma8_collision hz⟩

end MarkovEquilibrium.Revision.Branches
