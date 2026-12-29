import MarkovEquilibrium.DemandBrouwer
import MarkovEquilibrium.UniformTightness
import MarkovEquilibrium.FiniteTruncation

/-!
# Embed each clearing finite market on the infinite node set

Past its horizon, set prices to zero and consumption to endowments.
These are padded coordinates for the compactness argument. No household
optimality condition at zero prices is used.
-/

noncomputable section
open scoped BigOperators
open Classical
namespace MarkovEquilibrium.FiniteLimit
open Model FinitePrimitives FiniteTruncation Continuation TreeProbability
open ContinuationAccounting ContinuationTails PrimitiveBounds UniformTightness

variable {H S J : Type*} [Fintype H] [Fintype S]
variable (M : Economy H S) (T : EventTree M J)

structure Cut (K : ℕ) (μ : H → ℝ) (z : AllocationPrices H J) : Prop where
  mu_pos : ∀ h, 0 < μ h
  price_pos : ∀ n, T.depth n ≤ K → 0 < z.price n
  price_zero : ∀ n, K < T.depth n → z.price n = 0
  consumption_pos : ∀ h n, 0 < z.consumption h n
  clearing : ∀ n, ∑ h, z.consumption h n = M.resources (T.shock n)
  wealth_nonneg : ∀ h n, 0 ≤ infiniteWealth M T h z.price (z.consumption h) n
  multiplier_drop : ∀ h n, nodeQ M T z n h ≤ incomingQ M T μ z h n
  complementarity : ∀ h n,
    (incomingQ M T μ z h n - nodeQ M T z n h) *
      infiniteWealth M T h z.price (z.consumption h) n = 0

def pad (K : ℕ) (p : Node M T K → ℝ) (c : H → Node M T K → ℝ) :
    AllocationPrices H J where
  price := fun n => if hn : n ∈ truncationSet M T K then p ⟨n, hn⟩ else 0
  consumption := fun h n => if hn : n ∈ truncationSet M T K then c h ⟨n, hn⟩
    else M.endowment h (T.shock n)

variable {M T} {K : ℕ} {μ : H → ℝ} {z : AllocationPrices H J}

theorem Cut.price_nonneg (hz : Cut M T K μ z) (n : J) : 0 ≤ z.price n := by
  rcases le_or_gt (T.depth n) K with h | h
  · exact (hz.price_pos n h).le
  · exact (hz.price_zero n h).ge

theorem Cut.consumption_le_resources (hz : Cut M T K μ z) (h : H) (n : J) :
    z.consumption h n ≤ M.resources (T.shock n) := by
  rw [← hz.clearing n]
  exact Finset.single_le_sum (fun h _ => (hz.consumption_pos h n).le) (Finset.mem_univ h)

theorem Cut.finite_support (hz : Cut M T K μ z) (f : J → ℝ) :
    Summable (fun n => z.price n * f n) := by
  apply summable_of_ne_finset_zero (s := truncationSet M T K)
  intro n hn
  rw [hz.price_zero n (lt_of_not_ge ((mem_truncationSet_iff M T K n).not.mp hn)), zero_mul]

theorem Cut.finite_present_value (hz : Cut M T K μ z) :
    Summable (fun n => z.price n * M.resources (T.shock n)) :=
  hz.finite_support _

theorem after_zero (hz : ∀ n, K < T.depth n → z.price n = 0) (h : H) (v : J)
    (hv : K < T.depth v) : infiniteWealth M T h z.price (z.consumption h) v = 0 := by
  refine (tsum_congr (g := fun _ : J => (0:ℝ)) ?_).trans tsum_zero
  intro n
  split_ifs with ha
  · rw [hz n (hv.trans_le (Compatibility.ancestor_depth T.toRootedTree ha)), zero_mul]
  · rfl

variable (M T K)
theorem pad_sum (p : Node M T K → ℝ) (c : H → Node M T K → ℝ)
    (f : J → ℝ → ℝ) (h : H) :
    (∑' n, (pad M T K p c).price n * f n ((pad M T K p c).consumption h n)) =
      ∑ n, p n * f n.val (c h n) := by
  rw [tsum_eq_sum (s := truncationSet M T K)]
  · rw [← sum_nodes]
    apply Finset.sum_congr rfl
    intro n _
    simp only [pad, dif_pos n.property]
  · intro n hn
    simp only [pad, dif_neg hn, zero_mul]

theorem pad_wealth (hμ : ∀ h, 0 < μ h) (p : Node M T K → ℝ)
    (c : H → Node M T K → ℝ) (h : H) (v : Node M T K) :
    infiniteWealth M T h (pad M T K p c).price ((pad M T K p c).consumption h) v.val =
      finiteWealth (economy M T μ hμ K) h p (c h) v := by
  have he := pad_sum M T K p c
    (fun n x => if T.toRootedTree.Ancestor v.val n then x - M.floor h (T.shock n) else 0) h
  simpa only [infiniteWealth, finiteWealth, economy, ancestor_iff, mul_ite, mul_zero] using he

theorem pad_cut [Countable J] (hμ : ∀ h, 0 < μ h) (p : Node M T K → ℝ)
    (c : H → Node M T K → ℝ)
    (hc : IsFiniteClearing (economy M T μ hμ K) p c) :
    Cut M T K μ (pad M T K p c) := by
  let E := economy M T μ hμ K
  let a := pad M T K p c
  obtain ⟨nu, hk⟩ := auxiliary_profile_has_KKT E (finiteKKT_exists E) ⟨p, hc.1⟩ c hc.2.1
  have hout (n : J) (hn : K < T.depth n) : a.price n = 0 := by
    simp only [a, pad, dif_neg ((mem_truncationSet_iff M T K n).not.mpr (not_le.mpr hn))]
  have heff (h : H) (n : Node M T K) : nodeQ M T a n.val h = effectiveQ E nu h n := by
    rw [finiteKKT_effectiveQ_canonical E p c nu hk]
    simp only [nodeQ, canonicalQ, a, pad, dif_pos n.property, E, economy]
  have hinc (h : H) (n : Node M T K) :
      incomingQ M T μ a h n.val - nodeQ M T a n.val h = nu h n := by
    rw [heff]
    unfold incomingQ
    split_ifs with hroot
    · have hn : n = E.tree.root := Subtype.ext hroot
      rw [hn, effectiveQ_root]
      change μ h - (μ h - _) = _
      ring
    · have hn : n ≠ E.tree.root := fun he => hroot (congrArg Subtype.val he)
      rw [effectiveQ_edge E nu h n hn, ← heff]
      change nodeQ M T a (T.parent n.val) h - (nodeQ M T a (T.parent n.val) h - _) = _
      ring
  have hp (n : J) (hn : T.depth n ≤ K) : 0 < a.price n := by
    have hn' := (mem_truncationSet_iff M T K n).mpr hn
    simpa only [a, pad, dif_pos hn'] using hc.1 ⟨n, hn'⟩
  have hcpos (h : H) (n : J) : 0 < a.consumption h n := by
    simp only [a, pad]
    split_ifs
    · exact hk.2.1 h _
    · exact add_pos_of_pos_of_nonneg (M.floor_pos _ _) (M.pledgeable_nonneg _ _)
  refine ⟨hμ, hp, hout, hcpos, ?_, ?_, ?_, ?_⟩
  · intro n
    by_cases hn : n ∈ truncationSet M T K
    · simpa only [pad, dif_pos hn, economy] using hc.2.2 ⟨n, hn⟩
    · simp only [pad, dif_neg hn, Economy.resources]
  · intro h n
    rcases le_or_gt (T.depth n) K with hn | hn
    · let v : Node M T K := ⟨n, (mem_truncationSet_iff M T K n).mpr hn⟩
      exact (pad_wealth M T K hμ p c h v).symm ▸ (hk.2.2.1 h).2 v
    · exact (after_zero (M := M) (T := T) (z := a) hout h n hn).ge
  · intro h n
    rcases le_or_gt (T.depth n) K with hn | hn
    · let v : Node M T K := ⟨n, (mem_truncationSet_iff M T K n).mpr hn⟩
      exact sub_nonneg.mp ((hk.2.2.2.1 h v).trans (hinc h v).ge)
    · have hnonneg : 0 ≤ incomingQ M T μ a h n := by
        unfold incomingQ
        split_ifs
        · exact (hμ h).le
        · have hnpr : 0 ≤ a.price (T.parent n) := by
            rcases le_or_gt (T.depth (T.parent n)) K with hle | hgt
            · exact (hp _ hle).le
            · exact (hout _ hgt).ge
          exact div_nonneg (mul_nonneg (utilityWeight_pos M T h _).le
            (Real.rpow_pos_of_pos (hcpos h _) _).le) hnpr
      have hz : nodeQ M T a n h = 0 := by unfold nodeQ; rw [hout n hn, div_zero]
      exact hz.le.trans hnonneg
  · intro h n
    rcases le_or_gt (T.depth n) K with hn | hn
    · let v : Node M T K := ⟨n, (mem_truncationSet_iff M T K n).mpr hn⟩
      change (incomingQ M T μ a h v.val - nodeQ M T a v.val h) *
        infiniteWealth M T h a.price (a.consumption h) v.val = 0
      rw [hinc, pad_wealth M T K hμ p c h v]
      exact hk.2.2.2.2.2.2 h v
    · rw [after_zero (M := M) (T := T) (z := a) hout h n hn, mul_zero]

end MarkovEquilibrium.FiniteLimit
