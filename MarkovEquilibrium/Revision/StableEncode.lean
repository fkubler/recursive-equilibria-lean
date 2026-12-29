import MarkovEquilibrium.Revision.StableRecover
noncomputable section
namespace MarkovEquilibrium.Revision.Stable
open Model Classical Set Filter Topology PaperCE CanonicalTree TreeProbability
open PrimitiveBounds UniformTightness ContinuationAccounting TwoPV Continuation
set_option maxHeartbeats 1400000
variable {H S J : Type*} [Fintype H] [Fintype S]
variable {M : Economy H S} {T : EventTree M J} {s : S}

variable [Nonempty H] [Countable J] {z : AllocationPrices H J}
local notation "s₀" => T.shock T.root

def payouts (M : Economy H S) (T : EventTree M J) (z : AllocationPrices H J) (i : H) :=
  subtreeFlow M T (fun v => z.price v * M.pledgeable i (T.shock v))

def encode (M : Economy H S) (T : EventTree M J) (z : AllocationPrices H J) : Vec H S :=
  fun l =>
    let n := follow T l
    let b := 0 < mass M (T.shock T.root) l
    (if b then z.price n else 0,fun i => z.consumption i n,
      fun i => if b then infiniteWealth M T i z.price (z.consumption i) n else 0,
      fun i => if b then payouts M T z i n else 0)


lemma on_tree (T : EventTree M J) (z : AllocationPrices H J) (n : J) :
    p (encode M T z) (addr T n) = z.price n ∧
    (∀ i, c (encode M T z) (addr T n) i = z.consumption i n) ∧
    (∀ i, W (encode M T z) (addr T n) i = infiniteWealth M T i z.price (z.consumption i) n) ∧
    ∀ i, D (encode M T z) (addr T n) i = payouts M T z i n := by
  simp only [p,c,W,D,encode,follow_addr,if_pos (Graph.valid T n),forall_const,and_self]

lemma q_eq (T : EventTree M J) (z : AllocationPrices H J) (v : J) (i : H) :
    nodeQ M T z v i = U M (T.shock T.root) (encode M T z) (addr T v) i / p (encode M T z) (addr T v) := by
  rw [U,(addr_info T v).1,(addr_info T v).2.1,(addr_info T v).2.2,
    (on_tree T z v).1,(on_tree T z v).2.1]
  rfl

lemma off_tree (T : EventTree M J) (z : AllocationPrices H J) {l : List S}
    (hl : ¬ 0 < mass M (T.shock T.root) l) :
    p (encode M T z) l = 0 ∧ (∀ i, W (encode M T z) l i = 0) ∧ (∀ i, D (encode M T z) l i = 0) ∧
    (∀ i, U M (T.shock T.root) (encode M T z) l i = 0) ∧ ∀ t, ¬ 0 < mass M (T.shock T.root) (t::l) := by
  have h := le_antisymm (le_of_not_gt hl) (mass_nonneg M _ _)
  simp only [p,W,D,encode,if_neg hl,U,h,mass,mul_zero,zero_mul,lt_self_iff_false,
    not_false_eq_true,forall_const,and_self] <;> simp

lemma missing (T : EventTree M J) (z : AllocationPrices H J) (v : J) (t : S)
    (ht : M.transition (T.shock v) t = 0) (i : H) :
    W (encode M T z) (t::addr T v) i = 0 ∧ D (encode M T z) (t::addr T v) i = 0 := by
  have hh := off_tree T z (l := t::addr T v)
    (by rw [mass,(addr_info T v).1,ht,mul_zero]; exact lt_irrefl _)
  exact ⟨hh.2.1 i,hh.2.2.1 i⟩


variable {μ : H → ℝ} (hz : InnerConfiguration M T μ z)
include hz

lemma paid (i : H) : Summable fun v => z.price v * M.pledgeable i (T.shock v) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (hz.price_pos n).le (M.pledgeable_nonneg _ _))
    (fun n => mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (M.floor_pos i (T.shock n)).le)
      (hz.price_pos n).le) (price_endowment M T _ hz.price_pos hz.finite_present_value i)

lemma payout_bounds (i : H) (v : J) :
    0 ≤ payouts M T z i v ∧ payouts M T z i v ≤ dividendCap M * z.price v := by
  constructor
  · apply tsum_nonneg
    intro n
    split
    · exact mul_nonneg (hz.price_pos n).le (M.pledgeable_nonneg _ _)
    exact le_rfl
  apply le_trans _ (inner_dividend_bound hz v)
  apply Summable.tsum_le_tsum _ (subtreeFlow_summable M T (paid hz i) v)
    (subtreeFlow_summable M T (dividendFlow_summable M T hz) v)
  intro n
  split
  · exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => M.pledgeable_nonneg j (T.shock n)) (Finset.mem_univ i))
      (hz.price_pos n).le
  exact le_rfl

lemma money (l : List S) (i : H) :
    (0 ≤ W (encode M T z) l i ∧ W (encode M T z) l i ≤ dividendCap M * p (encode M T z) l) ∧
    (0 ≤ D (encode M T z) l i ∧ D (encode M T z) l i ≤ dividendCap M * p (encode M T z) l) := by
  by_cases hl : 0 < mass M (T.shock T.root) l
  · rw [← follow_info T hl, (on_tree T z _).1, (on_tree T z _).2.2.1, (on_tree T z _).2.2.2]
    refine ⟨⟨hz.wealth_nonneg _ _,?_⟩,payout_bounds hz _ _⟩
    apply le_trans _ (inner_dividend_bound hz _)
    rw [← sum_wealth_eq_dividendValue M T hz]
    exact Finset.single_le_sum (fun j _ => hz.wealth_nonneg j _) (Finset.mem_univ i)
  have h := off_tree T z hl
  simp [h.1,h.2.1,h.2.2.1]

lemma cap (hr : z.price T.root = 1) (l : List S) : 0 ≤ p (encode M T z) l ∧ p (encode M T z) l ≤ K M := by
  by_cases hl : 0 < mass M (T.shock T.root) l
  · rw [← follow_info T hl,(on_tree T z _).1]
    let v := follow T l
    have h := ContinuationTails.generation_price_bound M T hz (slackFloor_pos M) (dividendCap_pos M)
      (slackFloor_le M) (inner_dividend_bound hz) T.root (T.depth v)
    have hv := inner_dividend_bound hz T.root
    rw [hr,mul_one] at hv
    have hρ := contractionRatio_range M
    exact ⟨(hz.price_pos _).le,(Finset.single_le_sum (fun j _ => (hz.price_pos j).le)
      (ContinuationTails.mem_root_generation M T v)).trans (h.trans (div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left (dividendValue_nonneg M T hz T.root)
          (pow_le_one₀ hρ.1 hρ.2.le)).trans hv) (slackFloor_pos M).le))⟩
  rw [(off_tree T z hl).1]
  exact ⟨le_rfl,(div_pos (dividendCap_pos M) (slackFloor_pos M)).le⟩

end MarkovEquilibrium.Revision.Stable
