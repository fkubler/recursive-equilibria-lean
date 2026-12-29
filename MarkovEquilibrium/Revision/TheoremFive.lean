import MarkovEquilibrium.Revision.CentralIndexDegree
import MarkovEquilibrium.Revision.PairInterval
import MarkovEquilibrium.Revision.FloorShare
import MarkovEquilibrium.Revision.Hitting

/-! Appendix C.2. The degree argument supplies the central interval in
every nonempty subproblem. Pasting and the two-sided extension then give
Proposition 3, including the geometry required for the signed budget and
the cardinality bound of Theorem 5(a). Parts (b), (c) and (d) are in
Intervals, Common and Patience, respectively. -/
namespace MarkovEquilibrium.Revision
open Set Model Central
universe u
variable {S : Type u} [Fintype S]

theorem central_three : Jump.CentralExistence.{u} 3 :=
  fun _ _ _ small p => lemma12 small p

theorem proposition3 (small : Fintype.card S ≤ 3) (p : Problem S) :
    ∃ r, Valid p univ r ∧ Jump.Ready r.L :=
  Jump.proposition3_of_central le_rfl central_three small p

/-- For every admissible economy and initial event tree on at most
three shocks, including arbitrary divisions of pledgeable endowments. -/
theorem theorem5a {J : Type*} [Countable J] (M : Economy Bool S) (T : EventTree M J)
    (small : Fintype.card S ≤ 3) : TriangularMarkov M T :=
  theorem5a_of_central M T small (fun R _ _ hr p => central_three R (hr.trans small) p)

end MarkovEquilibrium.Revision
