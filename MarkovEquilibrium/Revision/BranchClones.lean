import MarkovEquilibrium.Revision.BranchTheorem
import MarkovEquilibrium.Cloning

/-! Step 14 of Appendix B.4, arbitrary real γ and any number of clones.
The conclusion includes the two strict tests (98) at all price scales.
The existence of post-root data satisfying (N) and the desired pledgeable
share is a separate hypothesis. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Branches
open Model Branch Cloning
set_option maxHeartbeats 1200000

lemma split_wealth {H K S J : Type*} [Fintype H] [Fintype K] [Fintype S] [Countable J]
    (D : Division H K) (M : Economy H S) (T : EventTree M J)
    (x : AllocationPrices H J) (h : K) (v : J) :
    infiniteWealth (D.economy M) (D.tree M T) h (D.split x).price
      ((D.split x).consumption h) v =
    D.α h * infiniteWealth M T (D.owner h) x.price (x.consumption (D.owner h)) v := by
  classical
  unfold infiniteWealth
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases hv : T.toRootedTree.Ancestor v n
  · rw [if_pos (show (D.tree M T).toRootedTree.Ancestor v n from hv),if_pos hv]
    change x.price n * (D.α h * x.consumption (D.owner h) n -
      D.α h * M.floor (D.owner h) (T.shock n)) = _
    ring
  · rw [if_neg (show ¬(D.tree M T).toRootedTree.Ancestor v n from hv),if_neg hv,mul_zero]

lemma strict_at_all_prices {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
    {M : Economy H S} {T : EventTree M J} {κ : ℝ} (hk : 0 < κ)
    (i : H) (v : J) (hs : ∀ w, PaperCE.Equilibrium M T w → w.price T.root = κ →
      0 < infiniteWealth M T i w.price (w.consumption i) v)
    {z} (hz : PaperCE.Equilibrium M T z) :
    0 < infiniteWealth M T i z.price (z.consumption i) v := by
  classical
  let a := κ / z.price T.root
  have ha : 0 < a := div_pos hk (hz.positive _)
  let w : AllocationPrices H J := ⟨fun n => a * z.price n,z.consumption⟩
  have hw : PaperCE.Equilibrium M T w := by
    refine ⟨fun n => mul_pos ha (hz.positive n),hz.consumption_pos,hz.clears,
      fun h => (hz.feasible h).rescale ha,?_⟩
    intro h c hc
    apply hz.optimal
    simpa only [w,inv_mul_cancel_left₀ ha.ne'] using
      hc.rescale (inv_pos.mpr ha)
  have h := hs w hw (div_mul_cancel₀ _ (hz.positive T.root).ne')
  have he : infiniteWealth M T i w.price (w.consumption i) v =
      a * infiniteWealth M T i z.price (z.consumption i) v := by
    simp only [infiniteWealth,w,← tsum_mul_left,mul_ite,mul_zero,mul_assoc]
  rw [he] at h
  exact pos_of_mul_pos_right h ha.le

variable [P : Data]

lemma branch_share (r : Root) (i : Bool) (t : I) :
    (econ r).slack (stage i t) = d i t := by
  simp [Economy.slack,pledge_stage,I]
  ring

lemma root_share (r : Root) :
    (econ r).slack 0 / (econ r).resources 0 = 1 - r.ε := by
  rw [E_origin]
  simp [Economy.slack,econ,pledge,I]
  ring

lemma all_shares (r : Root) {ι : ℝ} (hr : ι < 1-r.ε)
    (hd : ∀ i t, ι < d i t / supply i t) (s : Shock) :
    ι < (econ r).slack s / (econ r).resources s := by
  have h (i t) : ι < (econ r).slack (stage i t) / (econ r).resources (stage i t) := by
    rw [branch_share,E_stage]
    exact hd i t
  fin_cases s
  · exact hr.trans_eq (root_share r).symm
  · exact h true 0
  · exact h false 0
  · exact h true 1
  · exact h true 2

def Counterexample {K : Type*} [Fintype K] (N : Economy K Shock) (U : EventTree N Node)
    (κ : ℝ) : Prop :=
  (∃! z, PaperCE.Equilibrium N U z ∧ z.price U.root = κ) ∧
  (∀ z, PaperCE.Equilibrium N U z →
    ¬ ∃ c : Shock × (K → ℝ) → K → ℝ, ∀ n h, c (reducedState N U z n) h = z.consumption h n) ∧
  (∀ z, PaperCE.Equilibrium N U z →
    (∀ i h, 0 < infiniteWealth N U h z.price (z.consumption h) (path i 0)) ∧
    (∃ h, z.consumption h (path true 1) ≠ z.consumption h (path false 1)))

lemma clone_case {K : Type*} [Fintype K] (D : Division I K) {r : Root}
    (hs : UniqueAndNonMarkov r) :
    Counterexample (D.economy (econ r)) (D.tree (econ r) (events r)) r.κ := by
  refine ⟨D.unique_normalized _ _ hs.1,?_,?_⟩
  · intro w hw
    have hz := D.equilibrium_recovered _ _ hw
    rw [← D.proportional _ _ hw]
    rintro ⟨c,hc⟩
    have he :
        reducedState (D.economy (econ r)) (D.tree (econ r) (events r)) (D.split (D.recover w))
          (path true 1) =
        reducedState (D.economy (econ r)) (D.tree (econ r) (events r)) (D.split (D.recover w))
          (path false 1) := by
      have h := (hs.2.1 _ hz).1.1
      unfold reducedState at h ⊢
      rw [D.weights_split _ _ hz,D.weights_split _ _ hz]
      exact Prod.ext rfl (congrArg (D.up (econ r)) (congrArg Prod.snd h))
    obtain ⟨h,hne⟩ := (hs.2.1 _ hz).1.2
    have eq : (D.split (D.recover w)).consumption (D.rep h) (path true 1) =
        (D.split (D.recover w)).consumption (D.rep h) (path false 1) := by
      rw [← hc,← hc,he]
    simp only [Division.split,D.section_eq] at eq
    exact hne (mul_left_cancel₀ (D.pos _).ne' eq)
  · intro w hw
    have hz := D.equilibrium_recovered _ _ hw
    rw [← D.proportional _ _ hw]
    constructor
    · intro i h
      rw [split_wealth]
      exact mul_pos (D.pos h) (strict_at_all_prices r.pos (D.owner h) (path i 0)
        (fun _ hv hp => hs.2.2 _ hv hp i _) hz)
    · obtain ⟨h,hne⟩ := (hs.2.1 _ hz).1.2
      refine ⟨D.rep h,?_⟩
      simp only [Division.split,D.section_eq]
      exact fun he => hne (mul_left_cancel₀ (D.pos _).ne' he)

/-- Theorem 4, existence and uniqueness conclusion conditional only on
the finite branch construction. All steps at and before the branch
markets use the full infinite-horizon equilibrium definition. -/
theorem theorem4_given_branches (hn : ConditionN) (n : ℕ) (h : 3 ≤ n)
    {ι : ℝ} (hι : 0 ≤ ι) (hi : ι < (1 - 2/P.γ)^2)
    (hd : ∀ i t, ι < d i t / supply i t) :
    ∃ (N : Economy (Fin n) Shock) (U : EventTree N Node) (κ : ℝ),
      0 < κ ∧ (∀ j, N.gamma j = P.γ) ∧
      (∀ s, ι < N.slack s / N.resources s) ∧ Counterexample N U κ ∧
      U.toRootedTree = arbo ∧ U.shock = which ∧ N.transition = prob := by
  have hp : 0 < 2/P.γ := div_pos (by norm_num) risk_pos
  have hq : 2/P.γ < 1 := (div_lt_one risk_pos).mpr P.risk
  have hi' : ι < 1 := hi.trans (by nlinarith)
  obtain ⟨K,hK⟩ := theorem4_of_N hn
  let r : Root := ⟨max K 1,(1-ι)/2,lt_of_lt_of_le one_pos (le_max_right _ _),
    by linarith,by linarith⟩
  have hu := hK r (le_max_left _ _)
  have hr : ι < 1-r.ε := by change ι < 1 - (1-ι)/2; linarith
  let E : (I ⊕ Fin (n-3)) ≃ Fin n := Fintype.equivOfCardEq
    (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Nat.add_sub_of_le h])
  let D := (equalDivision (2:I) (n-3)).relabel E
  refine ⟨D.economy (econ r),D.tree (econ r) (events r),r.κ,r.pos,fun _ => rfl,?_,
    clone_case D hu,rfl,rfl,rfl⟩
  intro s
  have he : (D.economy (econ r)).slack s = (econ r).slack s :=
    D.total (fun h => (econ r).pledgeable h s)
  rw [he,D.resources]
  exact all_shares r hr hd s

end MarkovEquilibrium.Revision.Branches
