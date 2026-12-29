import MarkovEquilibrium.Revision.SharpCountRoot

/-! Theorem 6, sharpness. For n+1 shocks we count the root and one
arrival in each direction across each of the n adjacent pairs of shocks.
The type Option (Bool × Fin n) also covers the single-shock case. -/

noncomputable section
namespace MarkovEquilibrium.Revision.SharpCount
open Classical Model Compatibility Continuation PrimitiveBounds Regularity
  TreeProbability Restriction TreeIsomorphism Impatient

variable {n : ℕ} {J : Type*} [Countable J] {T : EventTree (economy n) J}
  {z : AllocationPrices Bool J}

omit [Countable J] in
lemma reaches (T : EventTree (economy n) J) (s t : Fin (n + 1)) :
    ∃ v, T.shock (T.parent v) = s ∧ T.shock v = t := by
  have hp (a b : Fin (n+1)) : 0 < (economy n).transition a b := by
    change 0 < 1 / ((n : ℝ) + 1)
    positivity
  obtain ⟨u, ⟨_, hu⟩, _⟩ := T.successor T.root s (hp _ _)
  obtain ⟨v, ⟨hv, he⟩, _⟩ := T.successor u t (hp _ _)
  exact ⟨v, (congrArg T.shock ((T.child_iff u v).mp hv).2).trans hu, he⟩

def target (i : Bool) (s : Fin n) : Fin (n+1) := if i then s.castSucc else s.succ

variable (hz : CompetitiveEquilibrium (economy n) T z)
include hz

lemma arrival (i : Bool) (s : Fin n) :
    ∃ v, T.shock v = target i s ∧ nodeWeights (economy n) T z (T.parent v) i <
      nodeWeights (economy n) T z v i := by
  have hlt : s.castSucc < s.succ := by exact Nat.lt_succ_self s.val
  cases i
  · obtain ⟨v, hv, hv'⟩ := reaches T s.castSucc s.succ
    refine ⟨v, hv', ?_⟩
    rw [weight hz, weight hz]
    exact shock_lt hz (by rw [hv, hv']; exact hlt)
  · obtain ⟨v, hv, hv'⟩ := reaches T s.succ s.castSucc
    refine ⟨v, hv', ?_⟩
    rw [weight hz, weight hz]
    have h := shock_lt hz (u := v) (v := T.parent v) (by rw [hv, hv']; exact hlt)
    linarith only [clear hz v, clear hz (T.parent v), h]

lemma distinct_root (i : Bool) (v : J) (hr : nodeWeights (economy n) T z (T.parent v) i <
    nodeWeights (economy n) T z v i) :
    nodeWeights (economy n) T z T.root ≠ nodeWeights (economy n) T z v := by
  intro he
  have hg : ∀ j, (economy n).gamma j ≤ 2 := by intro; change (1 : ℝ) ≤ 2; norm_num
  exact root_ne hz hg v (shock_eq hz he) i (half_pos (d_pos n)) (zero_on_rise _ _ hz i v hr) he

/-- At an upward arrival c₁ ≤ e₁, while a downward arrival at the
same shock has c₁ ≥ e₁+d. -/
lemma distinct_directions (u v : J)
    (hu : nodeWeights (economy n) T z (T.parent u) false < nodeWeights (economy n) T z u false)
    (hv : nodeWeights (economy n) T z (T.parent v) true < nodeWeights (economy n) T z v true) :
    nodeWeights (economy n) T z u ≠ nodeWeights (economy n) T z v := by
  intro he
  have hs := shock_eq hz he
  have hc := congrFun he false
  rw [weight hz, weight hz] at hc
  have h1 : z.consumption false u ≤ first (T.shock u) := cap hz u false hu
  have h2 : z.consumption true v ≤ 1 - d n - first (T.shock v) := cap hz v true hv
  rw [hs] at h1
  linarith only [h1, h2, hc, clear hz v, d_pos n]

theorem lower_count (hf : (Support (economy n) T z).Finite) :
    2 * (n+1) - 1 ≤ (Support (economy n) T z).ncard := by
  choose a ha hr using arrival hz
  let R : Option (Bool × Fin n) → J
    | none => T.root
    | some (i, s) => a i s
  let g : Option (Bool × Fin n) → Support (economy n) T z :=
    fun e => ⟨nodeWeights (economy n) T z (R e), R e, rfl⟩
  have inj : Function.Injective g := by
    intro e f hef
    have he : nodeWeights (economy n) T z (R e) = nodeWeights (economy n) T z (R f) :=
      congrArg Subtype.val hef
    rcases e with _ | ⟨i,s⟩ <;> rcases f with _ | ⟨j,t⟩
    · rfl
    · exact (distinct_root hz j _ (hr j t) he).elim
    · exact (distinct_root hz i _ (hr i s) he.symm).elim
    · change nodeWeights (economy n) T z (a i s) = nodeWeights (economy n) T z (a j t) at he
      have hs := shock_eq hz he
      rw [ha, ha] at hs
      cases i <;> cases j
      · rw [Fin.succ_injective n (show s.succ = t.succ from hs)]
      · exact (distinct_directions hz _ _ (hr false s) (hr true t) he).elim
      · exact (distinct_directions hz _ _ (hr false t) (hr true s) he.symm).elim
      · rw [Fin.castSucc_injective n (show s.castSucc = t.castSucc from hs)]
  letI := hf.fintype
  have h := Fintype.card_le_of_injective g inj
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, Set.Nat.card_coe_set_eq] at h
  omega

omit hz in
/-- Theorem 6, Step 5 for the specific i.i.d. economy. All initial shocks
work. The upper bound uses the uniqueness argument from Step 1. -/
theorem exact_count (he : PaperCE.Equilibrium (economy n) T z) :
    (Support (economy n) T z).Finite ∧ (Support (economy n) T z).ncard = 2 * (n+1) - 1 := by
  have hg : ∀ j, (economy n).gamma j ≤ 2 := by intro; change (1 : ℝ) ≤ 2; norm_num
  have hu : UniqueAtShocks (economy n) :=
    fun s => PaperPolicy.unique (economy n) (CanonicalTree.tree (economy n) s) hg
  have h := (bound_iff _ _ _ _).mp (support_of_unique _ _ hu he)
  rw [Fintype.card_fin] at h
  exact ⟨h.1, le_antisymm h.2 (lower_count ((PaperCE.equilibrium_iff _ _).mp he) h.1)⟩

omit hz in
/-- Theorem 6, sharpness for every positive number of shocks, with
nonvacuity witnessed on every tree. -/
theorem theorem6_sharp (N : ℕ) (hN : 0 < N) :
    ∃ M : Economy Bool (Fin N), (∀ i, M.gamma i = 1) ∧
      (∀ i s, M.taste i s = 1) ∧ (∀ s, M.resources s = 1) ∧
      ∀ {K : Type*} [Countable K] (U : EventTree M K),
        (∃ w, PaperCE.Equilibrium M U w) ∧ ∀ w, PaperCE.Equilibrium M U w →
          (Support M U w).Finite ∧ (Support M U w).ncard = 2 * N - 1 := by
  cases N with
  | zero => omega
  | succ k =>
    exact ⟨economy k, fun _ => rfl, fun _ _ => rfl, resources,
      fun U => ⟨Paper.theorem1a _ U, fun _ h => exact_count h⟩⟩

end MarkovEquilibrium.Revision.SharpCount
