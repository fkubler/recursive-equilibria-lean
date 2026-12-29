import MarkovEquilibrium.Revision.JumpInduction
import MarkovEquilibrium.Revision.JumpEquilibrium
import MarkovEquilibrium.Revision.CentralEconomy
import MarkovEquilibrium.Revision.CentralBounds

/-! Theorem 5(a), reduced to the central interval lemma. In contrast to
Theorem 5(b-d), the policy can be discontinuous at inherited ratios. -/
noncomputable section
namespace MarkovEquilibrium.Revision
open Model Central Statements Set Classical
open TwoPath (econ post)
universe u
variable {S : Type u} {J : Type*} [Fintype S]
variable (M : Economy Bool S) (T : EventTree M J)

namespace Jump

def pieces {P : Problem S} {r : Rule S} (h : Valid P univ r) : S → Piece := fun i =>
  { L := r.L i
    H₁ := r.X i
    H₂ := r.Y i
    pos₁ := fun k => h.x i k (mem_univ _)
    pos₂ := fun k => h.y i k (mem_univ _)
    fixed₁ := fun k => by
      rw [h.recX i (r.L i k) (mem_univ _),h.idem i k (mem_univ _)]
      exact (h.recX i k (mem_univ _)).symm
    fixed₂ := fun k => by
      rw [h.recY i (r.L i k) (mem_univ _),h.idem i k (mem_univ _)]
      exact (h.recY i k (mem_univ _)).symm
    complementary₁ := fun {k} => h.rise i k (mem_univ _)
    complementary₂ := fun {k} => h.fall i k (mem_univ _)
    idempotent := fun k => h.idem i k (mem_univ _) }

theorem consistent [Nonempty S] {r : Rule S}
    (h : Valid (economy (econ M) M.transition_sum) univ r) : Consistent M (pieces h) := by
  obtain ⟨F,hF⟩ := h.reach
  refine ⟨?_,⟨F,fun i k => hF i k (mem_univ _)⟩,h.bounded⟩
  intro i a k
  cases a
  · exact h.recX i k (mem_univ _)
  · exact h.recY i k (mem_univ _)

theorem plan_bound {B : S → Piece} (count : ∀ s x, (B s).L x = x →
    Covered (fun i => (B i).L) x) (x : ℝ) :
    SupportBound M T (plan M T B x) (triangle S) := by
  let y := K M T B x
  obtain ⟨F,hF,hx,hclose⟩ := count _ _ (K_fixed M T B x T.root)
  have mem : ∀ j, y j ∈ F := by
    let rec go (n : J) : y n ∈ F := by
      by_cases hr : n = T.root
      · subst n; exact hx
      rw [show y n = (B (T.shock n)).L (y (T.parent n)) from K_edge M T B x hr]
      exact hclose _ _ (go (T.parent n))
    termination_by T.depth n
    decreasing_by have := T.depth_parent n hr; omega
    exact go
  apply bound_of_scalar M T _ y (post M (T.shock T.root)) _ ⟨F,hF,mem⟩
  intro n
  rw [plan_weight,post_independent M (T.shock n) (T.shock T.root)]

end Jump

def TriangularMarkov : Prop :=
  ∃ P, (∀ y, ValidObservation (P y)) ∧
    ∃ z, PaperCE.Equilibrium M T z ∧ Represents M T P z ∧
      SupportBound M T z (Fintype.card S * (Fintype.card S + 1) / 2)

theorem theorem5a_of_rule [Countable J] {r : Rule S}
    (v : Valid (economy (econ M) M.transition_sum) univ r) (h : Jump.Ready r.L) :
    TriangularMarkov M T := by
  letI : Nonempty S := ⟨T.shock T.root⟩
  obtain ⟨x,hx⟩ := Jump.equilibrium M T _ (Jump.consistent M v) h.geo
  exact ⟨_,Jump.valid_policy M (Jump.pieces v), _, hx, Jump.represents_policy M T _ x,
    Jump.plan_bound M T (B := Jump.pieces v) h.count x⟩

/-- The only additional hypothesis is Lemma 12 for the relevant problem
class. The recursion, extension, budget closure and counting are proved. -/
theorem theorem5a_of_central [Countable J]
    (small : Fintype.card S ≤ 3) (central : Jump.CentralExistence.{u} (Fintype.card S)) :
    TriangularMarkov M T := by
  obtain ⟨r,v,h⟩ := Jump.proposition3_of_central small central le_rfl
    (economy (econ M) M.transition_sum)
  exact theorem5a_of_rule M T v h

end MarkovEquilibrium.Revision
