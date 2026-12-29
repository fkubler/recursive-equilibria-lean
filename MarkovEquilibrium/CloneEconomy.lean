import MarkovEquilibrium.CloneDemand

/-! Splitting any subset of households into finitely many clones. Fractions
may differ across clones. An equilibrium of the split economy necessarily
makes each clone consume its fraction of its original household's demand. -/
noncomputable section
namespace MarkovEquilibrium.Cloning
open Model Classical Compatibility Continuation PrimitiveBounds TreeProbability
variable {H K S J : Type*} [Fintype H] [Fintype K] [Fintype S]

/-- The ownership map, a chosen representative for each household, positive
shares, and the requirement that each original household is divided in full. -/
structure Division (H K : Type*) [Fintype H] [Fintype K] where
  owner : K → H
  rep : H → K
  section_eq : ∀ h, owner (rep h) = h
  α : K → ℝ
  pos : ∀ i, 0 < α i
  total : ∀ f : H → ℝ, ∑ i, α i * f (owner i) = ∑ h, f h

namespace Division
variable (D : Division H K) (M : Economy H S) (T : EventTree M J)

def economy : Economy K S where
  beta := M.beta
  beta_pos := M.beta_pos
  beta_lt_one := M.beta_lt_one
  gamma := fun i => M.gamma (D.owner i)
  gamma_pos := fun i => M.gamma_pos (D.owner i)
  taste := fun i => M.taste (D.owner i)
  taste_pos := fun i => M.taste_pos (D.owner i)
  floor := fun i s => D.α i * M.floor (D.owner i) s
  floor_pos := fun i s => mul_pos (D.pos i) (M.floor_pos _ s)
  pledgeable := fun i s => D.α i * M.pledgeable (D.owner i) s
  pledgeable_nonneg := fun i s => mul_nonneg (D.pos i).le (M.pledgeable_nonneg _ s)
  pledgeable_sum_pos := by
    intro s
    rw [D.total (fun h => M.pledgeable h s)]
    exact M.pledgeable_sum_pos s
  transition := M.transition
  transition_nonneg := M.transition_nonneg
  transition_sum := M.transition_sum

def tree : EventTree (D.economy M) J where
  toRootedTree := T.toRootedTree
  shock := T.shock
  probability := T.probability
  probability_pos := T.probability_pos
  probability_root := T.probability_root
  children := T.children
  child_iff := T.child_iff
  child_probability := T.child_probability
  successor := T.successor

lemma endow (i : K) (s : S) : (D.economy M).endowment i s = D.α i * M.endowment (D.owner i) s :=
  (mul_add _ _ _).symm

lemma resources : (D.economy M).resources = M.resources := by
  funext s
  simp only [Economy.resources,D.endow]
  exact D.total fun h => M.endowment h s

def split (z : AllocationPrices H J) : AllocationPrices K J where
  price := z.price
  consumption := fun i n => D.α i * z.consumption (D.owner i) n

def recover (w : AllocationPrices K J) : AllocationPrices H J where
  price := w.price
  consumption := fun h n => (D.α (D.rep h))⁻¹ * w.consumption (D.rep h) n

lemma recover_split (z : AllocationPrices H J) : D.recover (D.split z) = z := by
  have h : ∀ i, D.α i ≠ 0 := fun i => (D.pos i).ne'
  simp only [recover,split,D.section_eq, inv_mul_cancel_left₀ (h _)]

lemma split_sum (z : AllocationPrices H J) (n : J) :
    ∑ i, (D.split z).consumption i n = ∑ h, z.consumption h n :=
  D.total fun h => z.consumption h n

variable [Countable J]

lemma unscale {w : AllocationPrices K J}
    (hw : PaperCE.Equilibrium (D.economy M) (D.tree M T) w) (i : K) :
    Demand T.toRootedTree (utilityWeight M T (D.owner i)) (M.gamma (D.owner i))
      (fun n => M.floor (D.owner i) (T.shock n)) (fun n => M.endowment (D.owner i) (T.shock n))
      w.price (fun n => (D.α i)⁻¹ * w.consumption i n) := by
  apply (Demand.scale_iff (D.pos i)).mp
  simp only [mul_inv_cancel_left₀ (D.pos i).ne',←D.endow M]
  exact demands_of_ce _ _ hw i

lemma demand_recovered {w : AllocationPrices K J}
    (hw : PaperCE.Equilibrium (D.economy M) (D.tree M T) w) (h : H) :
    Demands M T (D.recover w) h := by
  have ho := D.unscale M T hw (D.rep h)
  rw [D.section_eq] at ho
  exact ho

theorem proportional {w : AllocationPrices K J}
    (hw : PaperCE.Equilibrium (D.economy M) (D.tree M T) w) :
    D.split (D.recover w) = w := by
  have hp := ((PaperCE.equilibrium_iff _ _).mp hw).1
  have eq : ∀ i, (D.recover w).consumption (D.owner i) =
      fun n => (D.α i)⁻¹ * w.consumption i n := by
    intro i
    exact Demand.unique (D.demand_recovered M T hw (D.owner i)) (D.unscale M T hw i)
      (utilityWeight_pos M T _) hp (M.gamma_pos _) (root_ancestor M T)
  have he : (D.split (D.recover w)).consumption = w.consumption := by
    funext i n
    change D.α i * (D.recover w).consumption (D.owner i) n = _
    rw [eq,mul_inv_cancel_left₀ (D.pos i).ne']
  exact congrArg (fun c => AllocationPrices.mk w.price c) he

theorem equilibrium_split {z : AllocationPrices H J} (hz : PaperCE.Equilibrium M T z) :
    PaperCE.Equilibrium (D.economy M) (D.tree M T) (D.split z) := by
  have h := (PaperCE.equilibrium_iff M T).mp hz
  refine ce_of_demands _ _ (z := D.split z) h.1 ?_ ?_ ?_
  · rw [D.resources]
    exact h.2.1
  · intro n
    rw [D.split_sum,D.resources]
    exact h.2.2.1 n
  · intro i
    unfold Demands
    simp only [D.endow]
    exact Demand.scale (demands_of_ce M T hz (D.owner i)) (D.pos i)

theorem equilibrium_recovered {w : AllocationPrices K J}
    (hw : PaperCE.Equilibrium (D.economy M) (D.tree M T) w) :
    PaperCE.Equilibrium M T (D.recover w) := by
  have h := (PaperCE.equilibrium_iff _ _).mp hw
  refine ce_of_demands _ _ (z := D.recover w) h.1 ?_ ?_ (D.demand_recovered M T hw)
  · have hv := h.2.1
    rw [D.resources] at hv
    exact hv
  · intro n
    rw [← D.split_sum, D.proportional M T hw, h.2.2.1, D.resources]
    rfl

theorem unique_normalized {κ : ℝ}
    (hu : ∃! z, PaperCE.Equilibrium M T z ∧ z.price T.root = κ) :
    ∃! w, PaperCE.Equilibrium (D.economy M) (D.tree M T) w ∧
      w.price (D.tree M T).root = κ := by
  obtain ⟨z,⟨hz,hzκ⟩,uniq⟩ := hu
  refine ⟨D.split z, ⟨D.equilibrium_split M T hz, hzκ⟩, ?_⟩
  rintro w ⟨hw,hwκ⟩
  rw [← uniq (D.recover w) ⟨D.equilibrium_recovered M T hw,hwκ⟩, D.proportional M T hw]

end Division
end MarkovEquilibrium.Cloning
