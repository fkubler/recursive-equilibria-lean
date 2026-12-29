import MarkovEquilibrium.Revision.Boundary
import MarkovEquilibrium.StationaryTail
import MarkovEquilibrium.Revision.SevenTheorem

/-! Statement interfaces with the paper's prescribed exponent and the
competitive-equilibrium version of the absorbing-tail lemma. -/
noncomputable section
namespace MarkovEquilibrium.Revision

open Model FinitePrimitives

section Finite
variable {H N : Type*} [Fintype H] [Fintype N] (M : FiniteEconomy H N)

def δ : ℝ :=
  max 0 (Finset.univ.sup' (@Finset.univ_nonempty H _ M.households_nonempty)
    (fun h => 1-2/M.gamma h))

def power := (1 + δ M)/2

lemma power_bounds : 1/2 ≤ power M ∧ (∀ h, 1-power M ≤ 1/M.gamma h) ∧
    2*power M-1 = δ M := by
  have hn : 0 ≤ δ M := le_max_left _ _
  refine ⟨by unfold power; linarith,?_,by unfold power; ring⟩
  intro h
  have hb : 1-2/M.gamma h ≤ δ M :=
    (Finset.le_sup' (fun j => 1-2/M.gamma j) (Finset.mem_univ h)).trans (le_max_right _ _)
  unfold power
  rw [show (2:ℝ)/M.gamma h = 2*(1/M.gamma h) by ring] at hb
  linarith

/-- Lemma 3, using precisely (8). -/
theorem lemma3 (hd : ∀ i, (δ M)^2 * M.resources i < M.resources i - ∑ h, M.floor h i) :
    (∀ x y, Boundary.Energy M x y (power M) 0) ∧
    ∀ x y c d ν ξ, FiniteKKT M x c ν → FiniteKKT M y d ξ →
      (∀ i, ∑ h, c h i = M.resources i) → (∀ i, ∑ h, d h i = M.resources i) →
      x = y ∧ c = d ∧ ν = ξ := by
  obtain ⟨hq,hσ,he⟩ := power_bounds M
  rw [← he] at hd
  exact ⟨fun x y => Boundary.lemma3 M x y _ (by linarith) hσ (fun i => (hd i).le),
    Boundary.lemma3_unique M _ (by linarith) hσ hd⟩

theorem lemma5 (hp : 0 < δ M)
    (hd : ∀ i, (δ M)^2 * M.resources i ≤ M.resources i - ∑ h, M.floor h i)
    (x y : PriceDomain N) (K : ℝ) (hK : 1 ≤ K)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ h i,
      demand M (Boundary.path x y (power M) t) h i ≤ K * M.floor h i) :
    0 < Boundary.gain (power M) K ∧
      Boundary.Energy M x y (power M) (Boundary.gain (power M) K) := by
  obtain ⟨hq,hσ,he⟩ := power_bounds M
  rw [← he] at hd
  exact Boundary.lemma5 M x y _ _ (by linarith) hσ hd (by linarith) hb

end Finite

theorem lemma6 {H S J : Type*} [Fintype H] [Fintype S] [Countable J]
    {M : Economy H S} {T : EventTree M J} {z : AllocationPrices H J}
    (hz : PaperCE.Equilibrium M T z ∨ ∃ μ, Continuation.InnerConfiguration M T μ z)
    (v : ℕ → J) (h0 : M.transition (T.shock (v 0)) (T.shock (v 0)) = 1)
    (hv : ∀ k, v (k+1) ∈ T.children (v k)) (k : ℕ) :
    T.shock (v k) = T.shock (v 0) ∧ z.price (v k) = M.beta ^ k * z.price (v 0) ∧
    (∀ h, z.consumption h (v k) = z.consumption h (v 0)) ∧
    nodeQ M T z (v k) = nodeQ M T z (v 0) := by
  rcases hz with hc | ⟨μ,hi⟩
  · exact StationaryTail.lemma5 (Restriction.ce_innerConfiguration M T
      ((PaperCE.equilibrium_iff M T).mp hc)) v h0 hv k
  · exact StationaryTail.lemma5 hi v h0 hv k

namespace Seven
open Shock

theorem no_policy {J : Type*} [Countable J] {M : Economy Bool Shock} (h : Matches M)
    (T : EventTree M J) (z : AllocationPrices Bool J) (hz : PaperCE.Equilibrium M T z) :
    ¬ ∃ C : Shock × (Bool → ℝ) → Bool → ℝ,
      ∀ n i, C (reducedState M T z n) i = z.consumption i n := by
  rintro ⟨C,hC⟩
  apply theorem3a h T z hz
  intro n m e i
  rw [← hC,← hC,e]

/-- In (c) only one floor changes. At every shock the second household
continues to own the full pledgeable residual. -/
theorem perturbation :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : ℝ, v ≠ v₀ → |v - v₀| < ε →
      ∃ r : Run, r.E.floor false b = v ∧
        (∀ h s, (h,s) ≠ (false,b) → r.E.floor h s = base.E.floor h s) ∧
        r.E.taste = base.E.taste ∧ r.E.beta = base.E.beta ∧
        r.E.gamma = base.E.gamma ∧ r.E.transition = base.E.transition ∧
        (∀ s, r.E.resources s = 1) ∧ (∀ s, r.E.pledgeable false s = 0) ∧
        r.T.shock r.T.root = base.T.shock base.T.root ∧
        r.Markov r.plan ∧ (Support r.E r.T r.plan).Finite := by
  obtain ⟨ε,hε,h⟩ := theorem3c
  refine ⟨ε,hε,fun v hn hl => ?_⟩
  obtain ⟨r,hv,hm,hf⟩ := h v hn hl
  refine ⟨r,hv,?_,rfl,rfl,rfl,rfl,unit_resources r.feasible,fun _ => rfl,rfl,hm,hf⟩
  intro j s hj
  cases j <;> cases s <;> first | rfl | exact (hj rfl).elim
end Seven

end MarkovEquilibrium.Revision
