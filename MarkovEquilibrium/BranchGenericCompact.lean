import MarkovEquilibrium.BranchGeneral

/-! # Uniform compactness for all data satisfying (N) -/

noncomputable section
namespace MarkovEquilibrium.Branch.Generic
open Model FinitePrimitives Filter Topology
variable (M : FiniteEconomy I I)

theorem compact_prices :
    ∃ lo hi : Triple, (∀ n, 0 < lo n) ∧
      ∀ᶠ x in 𝓝 (1:Triple), ∀ p c, IsFiniteClearing (withMu M (marginal M x)) p c →
        p ∈ Set.Icc lo hi := by
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ M.mu Finset.univ_nonempty
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ M.mu Finset.univ_nonempty
  let L := M.mu a / 2
  let U := M.mu b + 1
  have hl : 0 < L := half_pos (M.mu_pos a)
  have hu : 0 < U := add_pos (M.mu_pos b) zero_lt_one
  obtain ⟨lo,hi,hlo,_,hbox⟩ := uniform_clearing_box_bounds M L U hl hu
  have he : ∀ᶠ x in 𝓝 (1:Triple), ∀ h, (marginal M x).val h ∈ Set.Ioo L U := by
    apply eventually_all.mpr
    intro h
    have hs : (marginal M 1).val h ∈ Set.Ioo L U := by
      rw [marginal_ref]
      exact ⟨(half_lt_self (M.mu_pos a)).trans_le (ha h (Finset.mem_univ h)),
        (hb h (Finset.mem_univ h)).trans_lt (lt_add_one _)⟩
    exact ((continuous_apply h).comp (continuous_subtype_val.comp (marginal_cont M))).continuousAt.eventually
      (isOpen_Ioo.mem_nhds hs)
  refine ⟨lo,hi,hlo,?_⟩
  filter_upwards [he] with x hx p c hc
  let m := marginal M x
  let P : PriceDomain I := ⟨p,hc.1⟩
  have hd : demand (withMu M m) P = c := funext fun h =>
    ((((finite_demand_from_primitives (withMu M m)).2 P).2.2.1 h _).mp (hc.2.1 h)).symm
  have hs : BoxSigns lo hi p (fun n => M.resources n - ∑ h, demand (withMu M m) P h n) := by
    rw [hd]
    intro n
    have hcl : ∑ h, c h n = M.resources n := hc.2.2 n
    simp [hcl]
  obtain ⟨_,hl',hu'⟩ := hbox m (fun h => (hx h).1.le) (fun h => (hx h).2.le) P hs
  exact ⟨fun n => (hl' n).le,fun n => (hu' n).le⟩

theorem uniforms_near {w : Triple} {c ν : Plan} (hn : BranchCondition M w c ν)
    {R : Triple × Triple → Prop} (hR : ∀ᶠ z in 𝓝 ((1:Triple),w), R z) :
    ∀ᶠ x in 𝓝 (1:Triple), ∀ u, F M (x,u) = 0 → R (x,u) := by
  by_contra h
  obtain ⟨x,hx,hb⟩ := frequently_iff_seq_forall.mp (not_eventually.mp h)
  push_neg at hb
  choose u hu hnot using hb
  obtain ⟨lo,hi,hlo,hbox⟩ := compact_prices M
  have hp : ∀ᶠ k in atTop, (expPrice (u k)).val ∈ Set.Icc lo hi :=
    (hx.eventually hbox).mono fun k hk => hk _ _ (F_clear M _ _ (hu k))
  obtain ⟨p,hp',φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq' hp.frequently
  let v : Triple := fun i => Real.log (p i)
  have hv : Tendsto (u ∘ φ) atTop (𝓝 v) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hl := (tendsto_pi_nhds.mp ht i).log ((hlo i).trans_le (hp'.1 i)).ne'
    simpa [Function.comp_def,expPrice,v] using hl
  have hw := (hx.comp hφ.tendsto_atTop).prodMk_nhds hv
  have hz : F M (1,v) = 0 := tendsto_nhds_unique (((F_cont M).tendsto _).comp hw)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun k => (hu (φ k)).symm))
  have hc := F_clear M 1 v hz
  rw [map_ref] at hc
  have he : v = w := funext fun i => Real.exp_injective (congrFun (hn.unique _ _ hc).1 i)
  rw [he] at hw
  obtain ⟨k,hk⟩ := (hw.eventually hR).exists
  exact hnot (φ k) hk

end MarkovEquilibrium.Branch.Generic
