import MarkovEquilibrium.Revision.StableData
noncomputable section
namespace MarkovEquilibrium.Revision.Stable
open Model Classical Set Filter Topology PaperCE CanonicalTree TreeProbability
open PrimitiveBounds UniformTightness ContinuationAccounting TwoPV Continuation
set_option maxHeartbeats 1400000
variable {H S J : Type*} [Fintype H] [Fintype S]
variable {M : Economy H S} {T : EventTree M J} {s : S}

namespace Graph
variable {x : Vec H S}

lemma cp (g : Graph M s x) (l : List S) (i : H) : 0 < c x l i :=
  (uniformConsumptionFloor_pos M i).trans_le (g.cons l i).1

lemma up (g : Graph M s x) {l : List S} (hl : 0 < mass M s l) (i : H) :
    0 < U M s x l i :=
  mul_pos (mul_pos (mul_pos (pow_pos M.beta_pos _) hl) (M.taste_pos i _))
    (Real.rpow_pos_of_pos (g.cp l i) _)

lemma pp [Nonempty H] (g : Graph M s x) {l : List S} (hl : 0 < mass M s l) :
    0 < p x l := by
  induction l with
  | nil => rw [g.unit]; exact one_pos
  | cons t l ih =>
    have hm := (step_pos M s t l hl).1
    let i := Classical.arbitrary H
    exact pos_of_mul_pos_right ((mul_pos (g.up hl i) (ih hm)).trans_le (g.euler l t i))
      (g.up hm i).le

lemma off (g : Graph M s x) {l : List S} (hl : 0 < mass M s l) {t : S}
    (ht : M.transition (l.headD s) t = 0) (i : H) :
    W x (t::l) i = 0 ∧ D x (t::l) i = 0 := by
  obtain ⟨j,h⟩ := g.attains l t
  have hu : U M s x (t::l) j = 0 := by simp only [U,mass,ht,mul_zero,zero_mul]
  rw [hu,zero_mul] at h
  have hp := (mul_eq_zero.mp h.symm).resolve_left (g.up hl j).ne'
  exact ⟨le_antisymm ((g.wealth _ _).2.trans_eq (by rw [hp,mul_zero])) (g.wealth _ _).1,
    le_antisymm ((g.div _ _).2.trans_eq (by rw [hp,mul_zero])) (g.div _ _).1⟩

variable [Nonempty H] [Countable J]
def plan (T : EventTree M J) (x : Vec H S) : AllocationPrices H J :=
  ⟨fun v => p x (addr T v), fun i v => c x (addr T v) i⟩

lemma valid (T : EventTree M J) (v : J) : 0 < mass M (T.shock T.root) (addr T v) :=
  (addr_info T v).2.2.symm ▸ T.probability_pos v

variable (g : Graph M (T.shock T.root) x)
include g

lemma positive (v : J) : 0 < (plan T x).price v := g.pp (valid T v)

lemma clearing (v : J) : ∑ i, (plan T x).consumption i v = M.resources (T.shock v) := by
  have h := g.clear (addr T v)
  rw [(addr_info T v).1] at h
  exact mul_left_cancel₀ (g.positive v).ne' h

lemma bal (i : H) (v : J) :
    W x (addr T v) i = (plan T x).price v * ((plan T x).consumption i v - M.floor i (T.shock v)) +
      ∑ j ∈ T.children v, W x (addr T j) i := by
  rw [g.balance,(addr_info T v).1,sum_addr T v (fun l => W x l i) (fun t ht =>
    (g.off (valid T v) (by rwa [(addr_info T v).1]) i).1)]
  rfl


lemma psum : Summable (plan T x).price := by
  have b (v : J) : (∑ i, W x (addr T v) i) = (plan T x).price v * M.slack (T.shock v) +
      ∑ j ∈ T.children v, ∑ i, W x (addr T j) i := by
    conv_lhs => arg 2; ext i; rw [g.bal]
    rw [Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_comm (s := Finset.univ) (t := T.children v), g.clearing, resources_sub_floor_sum]
  have h := summable_balance M T
    (fun n => Finset.sum_nonneg fun i _ => (g.wealth _ i).1)
    (fun n => (mul_pos (g.positive n) (M.pledgeable_sum_pos (T.shock n))).le) b
  apply Summable.of_nonneg_of_le (fun n => (g.positive n).le) _ (h.div_const (slackFloor M))
  intro n
  exact (le_div_iff₀ (slackFloor_pos M)).mpr
    (mul_le_mul_of_nonneg_left (slackFloor_le M _) (g.positive n).le)

lemma pv : Summable (fun v => (plan T x).price v * M.resources (T.shock v)) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (g.positive n).le (resources_nonneg _ _))
    (fun n => mul_le_mul_of_nonneg_left (resources_le_cap _ _) (g.positive n).le)
    (g.psum.mul_right _)

lemma wval (i : H) (v : J) : infiniteWealth M T i (plan T x).price ((plan T x).consumption i) v =
    W x (addr T v) i := by
  have hc : Summable fun j => (plan T x).price j * (plan T x).consumption i j :=
    Summable.of_nonneg_of_le (fun n => (mul_pos (g.positive n) (g.cp _ i)).le)
      (fun n => mul_le_mul_of_nonneg_left (g.cons _ i).2 (g.positive n).le)
      (g.psum.mul_right _)
  have hf : Summable fun j => (plan T x).price j * M.floor i (T.shock j) :=
    Summable.of_nonneg_of_le (fun n => (mul_pos (g.positive n) (M.floor_pos i _)).le)
      (fun n => mul_le_mul_of_nonneg_left (floor_le_resources M i _) (g.positive n).le) g.pv
  apply balance_value M T (fun n => (g.wealth (addr T n) i).1)
    (Summable.of_nonneg_of_le (fun n => (g.wealth (addr T n) i).1)
      (fun n => (g.wealth (addr T n) i).2) (g.psum.mul_left _)) _ (g.bal i) v
  simpa only [mul_sub] using hc.sub hf

lemma q (v : J) (i : H) :
    nodeQ M T (plan T x) v i = U M (T.shock T.root) x (addr T v) i / p x (addr T v) := by
  rw [U,(addr_info T v).1,(addr_info T v).2.1,(addr_info T v).2.2]
  rfl


lemma inner : InnerConfiguration M T (nodeQ M T (plan T x) T.root) (plan T x) := by
  have cmp (i : H) (v : J) :
      nodeQ M T (plan T x) v i ≤ nodeQ M T (plan T x) (T.parent v) i ∧
      (nodeQ M T (plan T x) v i = nodeQ M T (plan T x) (T.parent v) i ∨
       infiniteWealth M T i (plan T x).price ((plan T x).consumption i) v = 0) := by
    by_cases hv : v = T.root
    · subst v; simp [T.parent_root]
    rw [g.q,g.q,g.wval,div_le_div_iff₀ (g.pp (valid T v)) (g.pp (valid T _)),
      div_eq_div_iff (g.pp (valid T v)).ne' (g.pp (valid T _)).ne',
      addr_step ((T.child_iff _ _).mpr ⟨hv,rfl⟩)]
    exact ⟨g.euler _ _ _,g.comp _ _ _⟩
  have eq (i : H) (v : J) : incomingQ M T (nodeQ M T (plan T x) T.root) (plan T x) i v =
      nodeQ M T (plan T x) (T.parent v) i := by
    unfold incomingQ
    split_ifs with h
    · rw [h,T.parent_root]
    rfl
  refine ⟨fun i => ?_,g.positive,fun i _ => g.cp _ i,g.clearing,g.pv,
    fun i v => ?_,fun i v => ?_,fun i v => ?_⟩
  · rw [g.q]
    exact div_pos (g.up (valid T _) _) (g.pp (valid T _))
  · rw [g.wval]; exact (g.wealth _ _).1
  · rw [eq]; exact (cmp i v).1
  · rw [eq]
    rcases (cmp i v).2 with h|h
    · rw [h,sub_self,zero_mul]
    rw [h,mul_zero]

lemma equilibrium : Equilibrium M T (plan T x) := by
  apply equilibrium_of_zero_net g.inner
  intro i
  have hd : Summable fun n => (plan T x).price n * M.pledgeable i (T.shock n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (g.positive n).le (M.pledgeable_nonneg _ _))
      (fun n => mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (M.floor_pos i (T.shock n)).le)
        (g.positive n).le) (price_endowment M T _ g.positive g.pv i)
  have b (v : J) : D x (addr T v) i = (plan T x).price v * M.pledgeable i (T.shock v) +
      ∑ j ∈ T.children v, D x (addr T j) i := by
    rw [g.payout,(addr_info T v).1,sum_addr T v (fun l => D x l i) (fun t ht =>
      (g.off (valid T v) (by rwa [(addr_info T v).1]) i).2)]
    rfl
  have hD := balance_value M T (fun n => (g.div (addr T n) i).1)
    (Summable.of_nonneg_of_le (fun n => (g.div (addr T n) i).1)
      (fun n => (g.div (addr T n) i).2) (g.psum.mul_left _)) hd b T.root
  have hW := g.wval i T.root
  simp only [infiniteWealth, subtreeFlow, root_ancestor,if_true,addr_root] at hD hW
  simp_rw [Economy.endowment,← sub_sub,mul_sub _ (_ - _)]
  rw [(netFlow_summable M T g.inner i).tsum_sub hd,hW,hD,g.budget,sub_self]
end Graph

end MarkovEquilibrium.Revision.Stable
