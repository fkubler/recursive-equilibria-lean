import MarkovEquilibrium.Revision.SevenNumbers

/-! The scalar hypotheses of the non-Markov argument, verified at
a fixed rational calibration. All inequalities are uniform in the
reachable long-return ratio z. -/
namespace MarkovEquilibrium.Revision.Seven.Game
open Set Scalar

theorem geometry (z : ℝ) (hz : z ∈ Icc 0.69 0.71) : ∃ Γ peak, Geometry z Γ peak := by
  obtain ⟨Γ,h⟩ := graph hz
  obtain ⟨r,hr,pr⟩ := poly_root
  exact ⟨Γ,r,H_strict,Q_mono,fun _ hx _ hy => h.sign hx hy,fun _ hx _ hy => h.zero hx hy,
    F_diag z,fun y _ => F_high z y,hr,h.increasing hr pr,h.decreasing hr pr,h.gap,
    h.gLo hz,h.gEll hz,h.g96 hz,h.g97 hz,h.g99 hz,h.g101 hz,h.g102 hz,h.g117 hz,
    h.g120 hz,h.g124 hz,h.gTop hz,
    qLo,qEll,q96,q97,q99,q101,q102,q109,q117,q120,q124,qTop,
    h.match_X,(h.reference hz).1,(h.reference hz).2,phi_bound⟩

end MarkovEquilibrium.Revision.Seven.Game
