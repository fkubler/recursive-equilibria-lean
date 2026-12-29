import MarkovEquilibrium.Revision.SharpCompact
import MarkovEquilibrium.Revision.SharpReduced
/-! Appendix B.4, Step 10. All equilibria have the predicted active
set and price ratio in any prescribed neighbourhood for sufficiently
small positive ε. -/
noncomputable section
open Set Real Classical Filter
open scoped Topology
namespace MarkovEquilibrium.Revision.ThreeRoots.Setup
open Model Branch
set_option maxHeartbeats 2200000
variable {γ ι : ℝ} (q : Setup γ ι)

theorem solutions_near (s : Selection q) (η : ℝ) (hη : 0 < η)
    (hsmall : q.Small η) (i : Bool) {D : Set ℝ} (hD : D ∈ 𝓝 (s.y i)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x z, q.Solution η ε i x z →
      prev z 1 1 < z 1 1 ∧
      (∀ h t, (h,t) ≠ ((1:I),(1:I)) → 0 < q.wealth η ε i x z h t) ∧
      x 1/x 2 ∈ D := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨E,hE,hfail⟩ := exists_seq_forall_of_frequently hn
  simp only [not_forall,Classical.not_imp] at hfail
  choose X Z sol bad using hfail
  have he : Tendsto E atTop (𝓝 0) := hE.mono_right nhdsWithin_le_nhds
  have pos : ∀ᶠ n in atTop, 0 < E n := hE.eventually self_mem_nhdsWithin
  have hbox : ∀ᶠ n in atTop, E n ∈ Icc (0:ℝ) 1 := by
    filter_upwards [pos,he.eventually (Iio_mem_nhds zero_lt_one)] with n hp hl
    exact ⟨hp.le,(mem_Iio.mp hl).le⟩
  let B : Triple × Plan := (fun _ => q.U,fun h _ => q.zmax η i h)
  have bound : ∀ᶠ n in atTop, (X n,Z n) ∈ Icc (0:Triple × Plan) B := by
    filter_upwards [hbox] with n hε
    exact ⟨⟨fun t => ((sol n).xp t).le,fun h t => zero_le_one.trans ((sol n).zp h t)⟩,
      (sol n).price_upper ⟨hη.le,hsmall.1⟩ hε,(sol n).z_upper hη hsmall hε⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 pos
  obtain ⟨⟨x,z⟩,_,τ,hτ,hlim⟩ := isCompact_Icc.tendsto_subseq' bound.frequently
  let w := fun k => τ (k+N)
  have htail : Tendsto (fun k => k+N) atTop atTop := tendsto_add_atTop_nat N
  have hx : Tendsto (fun k => X (w k)) atTop (𝓝 x) := hlim.fst_nhds.comp htail
  have hz : Tendsto (fun k => Z (w k)) atTop (𝓝 z) := hlim.snd_nhds.comp htail
  have he' : Tendsto (fun k => E (w k)) atTop (𝓝 0) := he.comp (hτ.tendsto_atTop.comp htail)
  have hsol : q.Solution η 0 i x z :=
    closed (fun k => sol (w k)) hη (fun k => hN _ ((Nat.le_add_left _ _).trans (hτ.id_le _)))
      he' hx hz
  obtain ⟨eq,lt,strict⟩ := hsol.strict s hη hsmall
  have a : ∀ᶠ k in atTop, prev (Z (w k)) 1 1 < Z (w k) 1 1 :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hz 1) 0).eventually_lt
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hz 1) 1) lt
  have b : ∀ᶠ k in atTop, ∀ h t, (h,t) ≠ ((1:I),(1:I)) →
      0 < q.wealth η (E (w k)) i (X (w k)) (Z (w k)) h t := by
    refine eventually_all.mpr fun h => eventually_all.mpr fun t => ?_
    by_cases e : (h,t) = ((1:I),(1:I))
    · exact Eventually.of_forall fun _ hn => (hn e).elim
    exact ((wealth_tendsto he' hx hz hsol.xp h t).eventually
      (Ioi_mem_nhds (strict h t e))).mono (fun _ h _ => h)
  have c : ∀ᶠ k in atTop, X (w k) 1 / X (w k) 2 ∈ D :=
    ((tendsto_pi_nhds.mp hx 1).div (tendsto_pi_nhds.mp hx 2) (hsol.xp 2).ne').eventually
      (eq.symm ▸ hD)
  obtain ⟨k,hk,hk',hk''⟩ := (a.and (b.and c)).exists
  exact bad (w k) ⟨hk,hk',hk''⟩

theorem approach (s : Selection q) (η : ℝ) (hη : 0 < η)
    (hsmall : q.Small η) (i : Bool) {D : Set ℝ} (hD : D ∈ 𝓝 (s.y i)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (hε : 0 < ε) (p : Triple) (c ν : Plan),
      FiniteKKT (q.M hη hε i) p c ν → IsFiniteClearing (q.M hη hε i) p c →
      0 < ν 1 1 ∧
      (∀ h t, (h,t) ≠ ((1:I),(1:I)) → 0 < finiteWealth (q.M hη hε i) h p (c h) t) ∧
      (priceRoot γ p 1 / priceRoot γ p 2) ∈ D := by
  filter_upwards [q.solutions_near s η hη hsmall i hD] with ε h hε p c ν hk hc
  obtain ⟨sol,_,_,b,w⟩ := q.decode hη hε hk hc
  obtain ⟨lt,strict,ratio⟩ := h _ _ sol
  exact ⟨(b 1 1).mpr lt,fun h t e => (strict h t e).trans_eq (w h t).symm,ratio⟩

end MarkovEquilibrium.Revision.ThreeRoots.Setup
