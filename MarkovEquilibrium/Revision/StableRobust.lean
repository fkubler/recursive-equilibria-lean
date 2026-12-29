import MarkovEquilibrium.Revision.StableClosed
import MarkovEquilibrium.Revision.StableExtract
import MarkovEquilibrium.Revision.StableRecover

/-!
# Robust failure of the Markov property from the two strict tests (98)

No support restriction on admissible perturbations is used. A comparison
between histories in the original tree is sufficient. All nearby economies
are tested on their own positive-probability histories.
-/
noncomputable section
namespace MarkovEquilibrium.Revision.Stable
open Model PaperCE
set_option maxHeartbeats 1300000
variable {H S J : Type*} [Fintype H] [Fintype S]
variable {M : Economy H S} {T : EventTree M J} {s : S}

/-- The six primitive perturbations may be simultaneous and may break
equality of the risk aversion coefficients. Every nearby equilibrium
fails Definition 2. There are such economies with full support. -/
def Robust (M : Economy H S) (s : S) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    (∀ N : Economy H S, Near M N ε →
      ∀ {J : Type} [Countable J] (U : EventTree N J), U.shock U.root = s →
        ∀ z, Equilibrium N U z → ¬ Markov N U z) ∧
    (∃ N : Economy H S, Near M N ε ∧ (∀ t u, 0 < N.transition t u) ∧
      N.floor = M.floor ∧ N.pledgeable = M.pledgeable ∧ N.taste = M.taste ∧
      N.beta = M.beta ∧ N.gamma = M.gamma)

variable [Nonempty H]

theorem robust_of_excluded (h : ¬ ∃ x, Graph M s x) : Robust M s := by
  letI : Nonempty S := ⟨s⟩
  obtain ⟨ε,hε,hn⟩ := excluded_near h
  refine ⟨ε,hε,?_,positive_near M hε⟩
  intro N hN J _ U hs z hz hm
  have hx := extract hz hm
  rw [hs] at hx
  exact hn N hN hx

variable [Countable J] {a b u v : J}

/-- A limit of Markov equilibria must satisfy equality of the two
consumptions whenever both arrival wealth vectors are strictly positive. -/
lemma Graph.equal_at_strict {x : Vec H S} (g : Graph M (T.shock T.root) x)
    (ha : a ∈ T.children T.root) (hb : b ∈ T.children T.root)
    (hu : u ∈ T.children a) (hv : v ∈ T.children b) (he : T.shock u = T.shock v)
    (wa : ∀ i, 0 < infiniteWealth M T i (Graph.plan T x).price ((Graph.plan T x).consumption i) a)
    (wb : ∀ i, 0 < infiniteWealth M T i (Graph.plan T x).price ((Graph.plan T x).consumption i) b) :
    ∀ i, (Graph.plan T x).consumption i u = (Graph.plan T x).consumption i v := by
  have aa : addr T a = [T.shock a] := by rw [addr_step ha,addr_root]
  have ab : addr T b = [T.shock b] := by rw [addr_step hb,addr_root]
  have au : addr T u = [T.shock u,T.shock a] := by rw [addr_step hu,aa]
  have av : addr T v = [T.shock u,T.shock b] := by rw [addr_step hv,ab,he]
  have pu : 0 < p x (addr T u) := g.positive u
  have pv : 0 < p x (addr T v) := g.positive v
  rw [au] at pu
  rw [av] at pv
  simp only [g.wval,aa,ab] at wa wb
  intro i
  change c x (addr T u) i = c x (addr T v) i
  rw [au,av]
  exact g.test _ _ _ pu pv wa wb i

/-- Step 15. The hypotheses are exactly the strict tests at the original
economy and a pair of length-two histories ending in the same shock. -/
theorem robust_of_strict (ha : a ∈ T.children T.root) (hb : b ∈ T.children T.root)
    (hu : u ∈ T.children a) (hv : v ∈ T.children b) (he : T.shock u = T.shock v)
    (h : ∀ z, Equilibrium M T z →
      (∀ i, 0 < infiniteWealth M T i z.price (z.consumption i) a) ∧
      (∀ i, 0 < infiniteWealth M T i z.price (z.consumption i) b) ∧
      (∃ i, z.consumption i u ≠ z.consumption i v)) :
    Robust M (T.shock T.root) := by
  apply robust_of_excluded
  rintro ⟨x,g⟩
  obtain ⟨wa,wb,i,hne⟩ := h _ g.equilibrium
  exact hne (g.equal_at_strict ha hb hu hv he wa wb i)

end MarkovEquilibrium.Revision.Stable
