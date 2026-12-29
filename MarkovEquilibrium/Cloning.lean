import MarkovEquilibrium.ClonePolicy

/-! Corollary 3 and Remark 2(v). The general results allow any number of
positive unequal shares. For the cardinality assertion equal shares of one
household suffice. -/
noncomputable section
namespace MarkovEquilibrium.Cloning
open Model Statements Classical
variable {H K S J : Type*} [Fintype H] [Fintype K] [Fintype S]

/-- Keep the original labels and add m more copies of h₀. -/
def equalDivision (h₀ : H) (m : ℕ) : Division H (H ⊕ Fin m) where
  owner := Sum.elim id (fun _ => h₀)
  rep := Sum.inl
  section_eq := fun _ => rfl
  α := Sum.elim (fun h => if h = h₀ then ((m:ℝ)+1)⁻¹ else 1) (fun _ => ((m:ℝ)+1)⁻¹)
  pos := by
    rintro (h|j)
    · simp only [Sum.elim_inl]
      split_ifs <;> positivity
    · simp only [Sum.elim_inr]
      positivity
  total := by
    intro f
    have he : ∀ h, (if h = h₀ then ((m:ℝ)+1)⁻¹ else 1) * f h =
        f h - (if h = h₀ then (m:ℝ) * (((m:ℝ)+1)⁻¹ * f h) else 0) := by
      intro h
      split_ifs
      · have hn : (m:ℝ)+1 ≠ 0 := by positivity
        field_simp
        ring
      · ring
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq, he, Finset.sum_sub_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,sub_add_cancel]

def Division.relabel {L : Type*} [Fintype L] (D : Division H K) (e : K ≃ L) :
    Division H L where
  owner := fun i => D.owner (e.symm i)
  rep := fun h => e (D.rep h)
  section_eq := fun h => by rw [e.symm_apply_apply, D.section_eq]
  α := fun i => D.α (e.symm i)
  pos := fun i => D.pos _
  total := fun f => (Equiv.sum_comp e.symm (fun i => D.α i * f (D.owner i))).trans (D.total f)

variable [Nonempty H] [Countable J]
variable (M : Economy H S) (T : EventTree M J)

/-- Remark 2(v). Cloning transports a valid continuous policy and the
represented competitive equilibrium. No restrictions on tastes or exponents. -/
theorem clone_markov [Nonempty K] [TopologicalSpace S] (D : Division H K)
    {P : StateSpace H S → ObservationSpace H} (hc : Continuous P)
    (hv : ∀ x, ValidObservation (P x)) {z : AllocationPrices H J}
    (hz : PaperCE.Equilibrium M T z) (hr : Represents M T P z) :
    Continuous (D.liftPolicy M P) ∧ (∀ x, ValidObservation (D.liftPolicy M P x)) ∧
      PaperCE.Equilibrium (D.economy M) (D.tree M T) (D.split z) ∧
      Represents (D.economy M) (D.tree M T) (D.liftPolicy M P) (D.split z) :=
  ⟨D.liftPolicy_cont M hc hv,fun _ => D.up_valid M (hv _),
    D.equilibrium_split M T hz,D.represents_split M T hz hr⟩

theorem extend [Nonempty K] (D : Division H K) (hγ : ∀ i, M.gamma i = 3) {κ : ℝ}
    (hu : ∃! z, PaperCE.Equilibrium M T z ∧ z.price T.root = κ)
    (hno : ∀ z, PaperCE.Equilibrium M T z → ¬ ∃ P, Represents M T P z) :
    ∃ N : Economy K S, ∃ U : EventTree N J, (∀ i, N.gamma i = 3) ∧
      (∃! z, PaperCE.Equilibrium N U z ∧ z.price U.root = κ) ∧
      (∀ z, PaperCE.Equilibrium N U z → ¬ ∃ P, Represents N U P z) :=
  ⟨D.economy M,D.tree M T,fun i => hγ (D.owner i),D.unique_normalized M T hu,
    D.no_markov M T hno⟩

/-- Corollary 3, starting from any base counterexample. -/
theorem corollary3 (m : ℕ) (hγ : ∀ i, M.gamma i = 3) {κ : ℝ}
    (hu : ∃! z, PaperCE.Equilibrium M T z ∧ z.price T.root = κ)
    (hno : ∀ z, PaperCE.Equilibrium M T z → ¬ ∃ P, Represents M T P z) :
    ∃ N : Economy (H ⊕ Fin m) S, ∃ U : EventTree N J, (∀ i, N.gamma i = 3) ∧
      (∃! z, PaperCE.Equilibrium N U z ∧ z.price U.root = κ) ∧
      (∀ z, PaperCE.Equilibrium N U z → ¬ ∃ P, Represents N U P z) :=
  extend M T (equalDivision (Classical.arbitrary H) m) hγ hu hno

/-- Corollary 3 with households labelled 0 through n-1. -/
theorem corollary3_fin (n : ℕ) (hn : Fintype.card H ≤ n) (hγ : ∀ i, M.gamma i = 3) {κ : ℝ}
    (hu : ∃! z, PaperCE.Equilibrium M T z ∧ z.price T.root = κ)
    (hno : ∀ z, PaperCE.Equilibrium M T z → ¬ ∃ P, Represents M T P z) :
    ∃ N : Economy (Fin n) S, ∃ U : EventTree N J, (∀ i, N.gamma i = 3) ∧
      (∃! z, PaperCE.Equilibrium N U z ∧ z.price U.root = κ) ∧
      (∀ z, PaperCE.Equilibrium N U z → ¬ ∃ P, Represents N U P z) := by
  haveI : NeZero n := ⟨(Fintype.card_pos.trans_le hn).ne'⟩
  let e : (H ⊕ Fin (n-Fintype.card H)) ≃ Fin n := Fintype.equivOfCardEq
    (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin, Nat.add_sub_of_le hn])
  exact extend M T ((equalDivision (Classical.arbitrary H) _).relabel e) hγ hu hno
end MarkovEquilibrium.Cloning
