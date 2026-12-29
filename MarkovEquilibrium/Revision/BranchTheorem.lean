import MarkovEquilibrium.Revision.BranchRoot
import MarkovEquilibrium.Revision.BranchLocal
import MarkovEquilibrium.Paper

/-! Appendix B, Part 4. Condition (N) implies uniqueness and failure of
a Markov representation for large root tastes. We use the already proved
existence theorem, and the contraction estimate for uniqueness. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Branches
open Model Branch
set_option maxHeartbeats 1000000
variable [P : Data] {r : Root} {z w : Stream}
local notation "M" => (econ r)
local notation "T" => (events r)

/-- Equation (95). -/
lemma normal_weights (hz : PaperCE.Equilibrium M T z) (hp : z.price origin = r.κ) :
    initial r z = lambda (rootC z) := by
  funext h
  rw [initial_eq hz,hp,mul_div_cancel_left₀ _ r.pos.ne']
  rfl

lemma normal_budget (hz : PaperCE.Equilibrium M T z) (hp : z.price origin = r.κ) :
    update r.κ 0 (net (readBranch z)) = rootC z := by
  apply (budget_iff r.pos _ _ _).mp
  intro h
  have he := net_budget hz h
  rw [hp] at he
  simpa only [Pi.zero_apply,sub_zero] using he

/-- The Lipschitz estimate in Step 12 forces identical initial consumption
if the post-root correspondence has Lipschitz constant less than κ. -/
lemma consumption_unique (hz : PaperCE.Equilibrium M T z) (hp : z.price origin = r.κ)
    (hw : PaperCE.Equilibrium M T w) (hp' : w.price origin = r.κ)
    {L : ℝ} (hL : L < r.κ)
    (h : dist (net (readBranch z)) (net (readBranch w)) ≤ L * dist (rootC z) (rootC w)) :
    rootC z = rootC w := by
  have hdist : dist (rootC z) (rootC w) =
      r.κ⁻¹ * dist (net (readBranch z)) (net (readBranch w)) := by
    rw [← normal_budget hz hp,← normal_budget hw hp']
    simp only [update,dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,sub_sub_sub_cancel_left,
      norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos r.pos]
    rw [norm_sub_rev]
  by_contra hn
  have he := mul_lt_mul_of_pos_right hL (dist_pos.mpr hn)
  exact (not_lt_of_ge h) (he.trans_eq (by
    rw [hdist,mul_inv_cancel_left₀ r.pos.ne']))

def NoMarkov (r : Root) (z : Stream) : Prop :=
  ¬ ∃ c : Shock × Triple → Triple, ∀ n i, c (reducedState (econ r) (events r) z n) i =
    z.consumption i n

lemma Collision.no_markov (h : Collision r z) : NoMarkov r z := by
  rintro ⟨c,hc⟩
  obtain ⟨he,i,hi⟩ := h
  exact hi (by rw [← hc,← hc,he])

/-- The conclusion for the three-household economy with the primitives
after the root specified by P. No normalization is imposed in the second
clause. -/
def UniqueAndNonMarkov (r : Root) : Prop :=
  (∃! z, PaperCE.Equilibrium (econ r) (events r) z ∧ z.price origin = r.κ) ∧
  (∀ z, PaperCE.Equilibrium (econ r) (events r) z → Collision r z ∧ NoMarkov r z) ∧
  (∀ z, PaperCE.Equilibrium (econ r) (events r) z → z.price origin = r.κ →
    ∀ i h, 0 < infiniteWealth (econ r) (events r) h z.price (z.consumption h) (path i 0))

theorem theorem4_of_N (hn : ConditionN) :
    ∃ K : ℝ, ∀ r : Root, K ≤ r.κ → UniqueAndNonMarkov r := by
  obtain ⟨f,δ,L,hd,_,hs,lip⟩ := local_budget hn
  refine ⟨max (L+1) ((2/3 * maxΓ * (3:ℝ)^P.γ)/δ),?_⟩
  intro r hr
  have hL : L < r.κ := (lt_add_one _).trans_le ((le_max_left _ _).trans hr)
  have near {v : Stream} (hv : PaperCE.Equilibrium (econ r) (events r) v) :
      rootC v ∈ Metric.closedBall (1:Triple) δ := root_near hd hv ((le_max_right _ _).trans hr)
  have selected {v : Stream} (hv : PaperCE.Equilibrium (econ r) (events r) v)
      (hp : v.price origin = r.κ) : Selected (initial r v) (f (rootC v)) := by
    rw [normal_weights hv hp]
    exact hs _ (near hv)
  have graph {v : Stream} (hv : PaperCE.Equilibrium (econ r) (events r) v)
      (hp : v.price origin = r.κ) : readBranch v = f (rootC v) :=
    funext fun i => ((selected hv hp).1 i _).mp (lemma8_restriction hv i)
  refine ⟨?_,?_,?_⟩
  · obtain ⟨z,hz⟩ := Paper.theorem1a (econ r) (events r)
    obtain ⟨v,hv,pv,_⟩ := PaperCE.normalize hz r.pos
    refine ⟨v,⟨hv,pv⟩,?_⟩
    rintro w ⟨hw,pw⟩
    have e : rootC w = rootC v := by
      apply consumption_unique hw pw hv pv hL
      rw [graph hw pw,graph hv pv]
      exact lip _ (near hw) _ (near hv)
    exact read_injective hw hv pw pv e (by rw [graph hw pw,graph hv pv,e])
  · intro z hz
    obtain ⟨v,hv,pv,hc,hw⟩ := PaperCE.normalize hz r.pos
    obtain ⟨hu,hsl,hdiff⟩ := selected hv pv
    have h := lemma8_collision hv _ hu hsl hdiff
    have he : Collision r z := by
      unfold Collision reducedState at h ⊢
      simpa only [hc,hw] using h
    exact ⟨he,he.no_markov⟩
  · intro z hz hp i h
    rw [← read_wealth_start hz,graph hz hp]
    exact (selected hz hp).2.1 i h

end MarkovEquilibrium.Revision.Branches
