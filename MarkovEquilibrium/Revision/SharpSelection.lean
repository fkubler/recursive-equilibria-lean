import MarkovEquilibrium.Revision.SharpData
noncomputable section
namespace MarkovEquilibrium.Revision.ThreeRoots
open Filter Set Topology
set_option maxHeartbeats 2400000


structure Selection {γ ι : ℝ} (q : Setup γ ι) where
  y : Bool → ℝ
  pos : ∀ i, 0 < y i
  diff : y false < y true
  sl : ∀ i, ψ γ (y i) < q.D
  root : ∀ i, residual γ q.d q.t q.K (y i) = 0
  simple : ∀ i, first γ q.d q.t q.K (y i) ≠ 0
  chosen : ∀ {i x w A C}, Reduced q i x w A C →
    w = y i ∧ A = 1 ∧ C = 1 ∧ (i = true → q.S₁ < q.wc x w C) ∧ (i = false → q.S₂ < q.wa x w C)


end MarkovEquilibrium.Revision.ThreeRoots
