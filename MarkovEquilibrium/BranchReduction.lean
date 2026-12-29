import MarkovEquilibrium.BranchRevenue
import MarkovEquilibrium.StationaryTail
import MarkovEquilibrium.Normalize

/-! Lemma 7 on the infinite example. Extract finite auxiliary demands
at the actual root consumption, preserving prices, budgets and wealth. -/
noncomputable section
namespace MarkovEquilibrium.Branch
open Model Continuation StationaryTail FinitePrimitives
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000

abbrev Stream := AllocationPrices I Node
def rootC (z : Stream) : Triple := fun h => z.consumption h origin
def readBranch (z : Stream) (i : Bool) : BranchResult :=
  (fun t => z.price (path i t.val) / annuity t.val,fun h t => z.consumption h (path i t.val))

variable {r : RootData} {z w : Stream}
local notation "M" => (economy r)
local notation "T" => (tree r)

theorem child_path (r : RootData) (i : Bool) (n : ℕ) :
    (tree r).children (path i n) = {path i (n+1)} := by cases i <;> rfl

theorem absorbed (r : RootData) (i : Bool) (k : ℕ) :
    (economy r).transition ((tree r).shock (path i (k+2))) ((tree r).shock (path i (k+2))) = 1 := by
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

theorem read_budget (hz : PaperCE.Equilibrium M T z) (hp : z.price origin = r.κ) :
    Budget r.κ r.s (rootC z) (revenue (readBranch z)) := by
  have hu := (PaperCE.equilibrium_iff M T).mp hz
  intro h
  let g := fun n => z.price n * (z.consumption h n - (economy r).endowment h ((tree r).shock n))
  let b := fun (i : Bool) (t : I) => (readBranch z i).1 t *
    ((readBranch z i).2 h t - (endow i h t + divd i t / 3))
  have hv := pv_sum g b (by
    intro i k
    change z.price _ * (z.consumption h _ - (economy r).endowment h (which _)) = _
    rw [(readback hz i k).1,(readback hz i k).2,which_path,ω_stage,mul_assoc])
  have he : (∑' n, g n) = 0 := by
    simp only [g,mul_sub]
    rw [((hu.2.2.2 h).1.2.1).tsum_sub ((hu.2.2.2 h).1.2.2.1),
      Compatibility.ce_budget_binding M T hu h,sub_self]
  rw [hv.tsum_eq] at he
  have ho : g origin = r.κ * (rootC z h - 1) - r.s h := by
    change z.price origin * (rootC z h - (economy r).endowment h 0) = _
    rw [hp,ω_origin,originalEndow]
    field_simp [r.pos.ne']
    <;> ring
  rw [ho] at he
  change _ + (∑ i : Bool, ∑ t, b i t) = 0
  simpa [add_comm,add_left_comm,add_assoc] using he

theorem root_q (hz : PaperCE.Equilibrium M T z) (hp : z.price origin = r.κ) (h : I) :
    nodeQ M T z origin h = μ h / (rootC z h)^3 := by
  unfold nodeQ
  rw [hp]
  change ((1/2:ℝ)^0 * 1 * (r.κ * μ h)) * (rootC z h)^(-(3:ℝ)) / r.κ = _
  have hc : 0 < rootC z h := hz.consumption_pos h origin
  rw [Real.rpow_neg hc.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  field_simp [r.pos.ne',hc.ne']
  <;> ring

theorem date_iff (t : I) (n : ℕ) : t.val ≤ n ↔ t ≤ date n := by
  rcases n with _|_|n <;> fin_cases t <;> simp [date,Fin.le_def] <;> omega

theorem read_wealth (hz : PaperCE.Equilibrium M T z) (i : Bool) (h t : I)
    (hx : ∀ h, 0 < rootC z h) :
    finiteWealth (nearbyMarket i (rootC z) hx) h (readBranch z i).1 ((readBranch z i).2 h) t =
      infiniteWealth M T h z.price (z.consumption h) (path i t.val) := by
  let g := fun n => if arbo.Ancestor (path i t.val) n then
      z.price n * (z.consumption h n - (economy r).floor h (which n)) else 0
  let b := fun (j : Bool) (v : I) => if i = j ∧ t ≤ v then
    (readBranch z j).1 v * ((readBranch z j).2 h v - endow j h v) else 0
  have hs := pv_sum g b (by
    intro j n
    unfold g b
    rw [ancestor_path,date_iff,(readback hz j n).1,(readback hz j n).2,which_path,e_stage,mul_assoc]
    split <;> simp)
  have ho : g origin = 0 := by
    unfold g
    rw [if_neg]
    intro hh
    exact path_ne i t.val ((Compatibility.ancestor_root_iff arbo _).mp hh)
  change _ = ∑' n, g n
  rw [hs.tsum_eq,ho,zero_add]
  cases i <;> simp [b,finiteWealth,nearbyMarket,market,ancestor]

def readNu (r : RootData) (z : Stream) (i : Bool) : Plan :=
  fun h t => nodeQ (economy r) (tree r) z (arbo.parent (path i t.val)) h -
    nodeQ (economy r) (tree r) z (path i t.val) h

theorem read_effective (hz : PaperCE.Equilibrium M T z) (hp : z.price origin = r.κ)
    (i : Bool) (h t : I) (hx : ∀ h, 0 < rootC z h) :
    effectiveQ (nearbyMarket i (rootC z) hx) (readNu r z i) h t =
      nodeQ M T z (path i t.val) h := by
  unfold effectiveQ
  change μ h / (rootC z h)^3 - (∑ v, if chain.Ancestor v t then readNu r z i h v else 0) = _
  rw [← root_q hz hp]
  fin_cases t <;> norm_num [Fin.sum_univ_succ,ancestor,readNu,Fin.le_def,parent_start,parent_path]
    <;> ring

theorem read_kkt (hz : PaperCE.Equilibrium M T z) (hp : z.price origin = r.κ)
    (i : Bool) (hx : ∀ h, 0 < rootC z h) :
    FiniteKKT (nearbyMarket i (rootC z) hx) (readBranch z i).1 ((readBranch z i).2)
      (readNu r z i) := by
  have hu := Restriction.ce_innerConfiguration M T ((PaperCE.equilibrium_iff M T).mp hz)
  have hc (h t : I) : 0 < (readBranch z i).2 h t := hz.consumption_pos _ _
  have he (h t : I) : readNu r z i h t = incomingQ M T (nodeQ M T z origin)
      z h (path i t.val) - nodeQ M T z (path i t.val) h := by
    rw [incomingQ,if_neg (show path i t.val ≠ (tree r).root from path_ne i t.val)]
    rfl
  refine ⟨fun t => div_pos (hz.positive _) (annuity_pos _),hc,
    fun h => ⟨fun t => (hc h t).le,fun t => ?_⟩,fun h t => ?_,fun h t => ?_,
    fun h t => ?_,fun h t => ?_⟩
  · rw [read_wealth hz]
    exact hu.wealth_nonneg _ _
  · rw [he]
    exact sub_nonneg.mpr (hu.multiplier_drop _ _)
  · rw [read_effective hz hp]
    exact PrimitiveBounds.inner_nodeQ_pos hu _ _
  · rw [read_effective hz hp,nodeQ,uw_path]
    have ht : date t.val = t := by fin_cases t <;> rfl
    rw [ht]
    change (market i).a h t * Real.rpow (z.consumption h (path i t.val)) (-(3:ℝ)) =
      z.price (path i t.val) / annuity t.val * (annuity t.val * (market i).a h t *
        Real.rpow (z.consumption h (path i t.val)) (-(3:ℝ)) / z.price (path i t.val))
    field_simp [(annuity_pos t.val).ne',(hz.positive (path i t.val)).ne']
    <;> ring
  · rw [he,read_wealth hz]
    exact hu.complementarity _ _

theorem lemma7 (hz : PaperCE.Equilibrium M T z) (hp : z.price origin = r.κ)
    (hs : ∑ h, r.s h = 0) :
    Solves Both revenue r.κ r.s (rootC z,readBranch z) := by
  have hx (h : I) : 0 < rootC z h := hz.consumption_pos _ _
  refine ⟨⟨(hz.clears origin).trans (E_origin r hs),hx⟩,fun i => ?_,read_budget hz hp⟩
  have hk := read_kkt hz hp i hx
  refine ⟨hx,hk.1,finiteKKT_isAuxiliaryDemand _ _ _ _ hk,fun t => ?_⟩
  have hc := hz.clears (path i t.val)
  change _ = (economy r).resources (which (path i t.val)) at hc
  rw [which_path,E_stage,show date t.val = t by fin_cases t <;> rfl] at hc
  exact hc
end MarkovEquilibrium.Branch
