import MarkovEquilibrium.Revision.Sweep

/-! Last crossing on a compact interval for Lemma 12. -/
namespace MarkovEquilibrium.Revision.Central.Index

theorem lastCross {f : ℝ → ℝ} (cf : Continuous f) {a b : ℝ} (hab : a < b)
    (ha : f a < 0) (hb : 0 < f b) :
    ∃ l, a < l ∧ l < b ∧ f l = 0 ∧ ∀ k ∈ Set.Icc l b, 0 ≤ f k := by
  obtain ⟨l,h,⟨_,_,e⟩,m⟩ := Sweep.Kernel.hit (fun (_ : Unit) => f)
    (fun _ => cf) hab.le ⟨(),Finset.mem_univ _,ha⟩ (fun _ => hb.le)
  exact ⟨l,h.1.lt_of_ne (fun ea => ha.ne ((congrArg f ea).trans e)),
    h.2.lt_of_ne (fun eb => hb.ne (e.symm.trans (congrArg f eb))),
    e,m () (Finset.mem_univ _)⟩

end MarkovEquilibrium.Revision.Central.Index
