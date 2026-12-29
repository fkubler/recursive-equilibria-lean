import MarkovEquilibrium.CloneEconomy
import MarkovEquilibrium.Statements

/-! The map on normalized multipliers induced by splitting households has a
continuous left inverse. Thus a Markov representation exists after cloning
exactly when one existed before cloning, including for continuous policies. -/
noncomputable section
namespace MarkovEquilibrium.Cloning
open Model Statements PrimitiveBounds
variable {H K S J : Type*} [Fintype H] [Fintype K] [Fintype S]

/-- A positive rescaling on marginal values, expressed in normalized weights. -/
def transform (σ : K → H) (b : K → ℝ) (w : H → ℝ) : K → ℝ :=
  normalizedInverse fun i => b i * (w (σ i))⁻¹

lemma transform_mem [Nonempty K] (σ : K → H) {b : K → ℝ} (hb : ∀ i, 0 < b i)
    {w : H → ℝ} (hw : w ∈ WeightDomain) : transform σ b w ∈ WeightDomain :=
  normalizedInverse_mem _ (fun i => mul_pos (hb i) (inv_pos.mpr (hw.1 _)))

lemma transform_eq [Nonempty H] (σ : K → H) (b : K → ℝ) {q : H → ℝ} (hq : ∀ h, 0 < q h) :
    transform σ b (normalizedInverse q) = normalizedInverse (fun i => b i * q (σ i)) := by
  have hsum : 0 < ∑ h, (q h)⁻¹ :=
    Finset.sum_pos (fun h _ => inv_pos.mpr (hq h)) Finset.univ_nonempty
  have he : (fun i => b i * ((normalizedInverse q) (σ i))⁻¹) =
      fun i => (∑ h, (q h)⁻¹) * (b i * q (σ i)) := by
    funext i
    simp only [normalizedInverse,div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  unfold transform
  rw [he,Restriction.normalizedInverse_scale _ hsum.ne']

lemma transform_cont [Nonempty K] (σ : K → H) {b : K → ℝ} (hb : ∀ i, 0 < b i) :
    Continuous (fun w : ↥(WeightDomain (H := H)) => transform σ b w.val) := by
  let f := fun (i : K) (w : ↥(WeightDomain (H := H))) => (b i * (w.val (σ i))⁻¹)⁻¹
  have hf : ∀ i w, 0 < f i w :=
    fun i w => inv_pos.mpr (mul_pos (hb i) (inv_pos.mpr (w.property.1 _)))
  have hc : ∀ i, Continuous (f i) := by
    intro i
    have hh : Continuous (fun w : ↥(WeightDomain (H := H)) => (w.val (σ i))⁻¹) :=
      ((continuous_apply _).comp continuous_subtype_val).inv₀ (fun w => (w.property.1 _).ne')
    exact (continuous_const.mul hh).inv₀ fun w =>
      (mul_pos (hb i) (inv_pos.mpr (w.property.1 _))).ne'
  exact continuous_pi fun i => (hc i).div (continuous_finset_sum _ fun j _ => hc j) fun w =>
    (Finset.sum_pos (fun j _ => hf j w) Finset.univ_nonempty).ne'

namespace Division
variable (D : Division H K) (M : Economy H S) (T : EventTree M J)

def factor (i : K) := (D.α i)^(-M.gamma (D.owner i))
lemma factor_pos (i : K) : 0 < D.factor M i := Real.rpow_pos_of_pos (D.pos i) _

def up := transform D.owner (D.factor M)
def down := transform D.rep (fun h => (D.factor M (D.rep h))⁻¹)

lemma marginal_split {z : AllocationPrices H J} (hc : ∀ h n, 0 < z.consumption h n) (n : J) :
    nodeQ (D.economy M) (D.tree M T) (D.split z) n =
      fun i => D.factor M i * nodeQ M T z n (D.owner i) := by
  funext i
  change utilityWeight M T (D.owner i) n *
    (D.α i * z.consumption (D.owner i) n)^(-M.gamma (D.owner i)) / z.price n = _
  rw [Real.mul_rpow (D.pos i).le (hc _ _).le]
  change _ = (D.α i)^(-M.gamma (D.owner i)) * (utilityWeight M T (D.owner i) n *
    (z.consumption (D.owner i) n)^(-M.gamma (D.owner i)) / z.price n)
  ring

variable [Nonempty H] [Nonempty K]

omit [Nonempty H] in
lemma down_up {w : H → ℝ} (hw : w ∈ WeightDomain) : D.down M (D.up M w) = w := by
  have hq : ∀ i, 0 < D.factor M i * (w (D.owner i))⁻¹ :=
    fun i => mul_pos (D.factor_pos M _) (inv_pos.mpr (hw.1 _))
  unfold up down
  refine (transform_eq D.rep (fun h => (D.factor M (D.rep h))⁻¹) hq).trans ?_
  funext h
  simp only [normalizedInverse, inv_mul_cancel_left₀ (D.factor_pos M _).ne',
    D.section_eq,inv_inv,hw.2,div_one]

omit [Nonempty H] in
lemma up_mem {w : H → ℝ} (hw : w ∈ WeightDomain) : D.up M w ∈ WeightDomain :=
  transform_mem _ (D.factor_pos M) hw

omit [Nonempty K] in
lemma down_mem {w : K → ℝ} (hw : w ∈ WeightDomain) : D.down M w ∈ WeightDomain :=
  transform_mem _ (fun i => inv_pos.mpr (D.factor_pos M (D.rep i))) hw

def upState (x : StateSpace H S) : StateSpace K S :=
  (x.1, ⟨D.up M x.2.val,D.up_mem M x.2.property⟩)
def downState (y : StateSpace K S) : StateSpace H S :=
  (y.1, ⟨D.down M y.2.val,D.down_mem M y.2.property⟩)
def upObs (x : ObservationSpace H) : ObservationSpace K :=
  (fun i => D.α i * x.1 (D.owner i), D.up M x.2)
def downObs (y : ObservationSpace K) : ObservationSpace H :=
  (fun h => (D.α (D.rep h))⁻¹ * y.1 (D.rep h), D.down M y.2)

omit [Nonempty H] in
lemma up_valid {x : ObservationSpace H} (hx : ValidObservation x) :
    ValidObservation (D.upObs M x) := ⟨fun i => mul_pos (D.pos i) (hx.1 _), D.up_mem M hx.2⟩

omit [Nonempty H] in
lemma down_upObs {x : ObservationSpace H} (hx : ValidObservation x) :
    D.downObs M (D.upObs M x) = x := by
  simp only [downObs,upObs,D.down_up M hx.2, inv_mul_cancel_left₀ (D.pos _).ne',D.section_eq]

lemma down_upState (x : StateSpace H S) : D.downState M (D.upState M x) = x := by
  refine Prod.ext rfl ?_
  exact Subtype.ext (D.down_up M x.2.property)

def liftPolicy (P : StateSpace H S → ObservationSpace H) (x : StateSpace K S) :=
  D.upObs M (P (D.downState M x))

theorem liftPolicy_cont [TopologicalSpace S] {P : StateSpace H S → ObservationSpace H}
    (hc : Continuous P) (hv : ∀ x, ValidObservation (P x)) :
    Continuous (D.liftPolicy M P) := by
  have hd : Continuous (D.downState M) :=
    continuous_fst.prodMk (((transform_cont D.rep (fun h =>
      inv_pos.mpr (D.factor_pos M (D.rep h)))).comp continuous_snd).subtype_mk _)
  let Q := fun x => P (D.downState M x)
  have hQ : Continuous Q := hc.comp hd
  have hw : Continuous (fun x => (⟨(Q x).2,(hv _).2⟩ : ↥(WeightDomain (H := H)))) :=
    hQ.snd.subtype_mk _
  exact (continuous_pi (fun i => continuous_const.mul ((continuous_apply (D.owner i)).comp
    hQ.fst))).prodMk ((transform_cont _ (D.factor_pos M)).comp hw)

variable [Countable J] {z : AllocationPrices H J}

lemma ce_weight (hz : PaperCE.Equilibrium M T z) (n : J) :
    nodeWeights M T z n ∈ WeightDomain :=
  normalizedInverse_mem _ (fun h => inner_nodeQ_pos (Restriction.ce_innerConfiguration M T
    ((PaperCE.equilibrium_iff M T).mp hz)) h n)

omit [Nonempty K] in
lemma weights_split (hz : PaperCE.Equilibrium M T z) (n : J) :
    nodeWeights (D.economy M) (D.tree M T) (D.split z) n = D.up M (nodeWeights M T z n) := by
  have hi := Restriction.ce_innerConfiguration M T ((PaperCE.equilibrium_iff M T).mp hz)
  unfold nodeWeights up
  rw [D.marginal_split M T hi.consumption_pos,
    transform_eq _ _ (fun h => inner_nodeQ_pos hi h n)]

omit [Nonempty K] in
lemma obs_split (hz : PaperCE.Equilibrium M T z) (n : J) :
    observation (D.economy M) (D.tree M T) (D.split z) n = D.upObs M (observation M T z n) := by
  unfold observation
  rw [D.weights_split M T hz]
  rfl

def state (hz : PaperCE.Equilibrium M T z) (n : J) : StateSpace H S :=
  (T.shock n, ⟨nodeWeights M T z (T.parent n),ce_weight M T hz _⟩)

lemma state_split (hz : PaperCE.Equilibrium M T z) (n : J) :
    state _ _ (D.equilibrium_split M T hz) n = D.upState M (state M T hz n) := by
  refine Prod.ext rfl ?_
  exact Subtype.ext (D.weights_split M T hz (T.parent n))

lemma represents_iff (hz : PaperCE.Equilibrium M T z) (P : StateSpace H S → ObservationSpace H) :
    Represents M T P z ↔ ∀ n, observation M T z n = P (state M T hz n) := by
  constructor
  · intro h n
    obtain ⟨_,hn⟩ := h n
    exact hn
  · intro h n
    exact ⟨ce_weight M T hz _,h n⟩

theorem represents_split (hz : PaperCE.Equilibrium M T z)
    {P : StateSpace H S → ObservationSpace H} (h : Represents M T P z) :
    Represents (D.economy M) (D.tree M T) (D.liftPolicy M P) (D.split z) := by
  rw [represents_iff _ _ (D.equilibrium_split M T hz)]
  intro n
  rw [D.obs_split M T hz,D.state_split M T hz, liftPolicy,D.down_upState,
    (represents_iff M T hz P).mp h n]

theorem represents_descent (hz : PaperCE.Equilibrium M T z)
    {P : StateSpace K S → ObservationSpace K}
    (h : Represents (D.economy M) (D.tree M T) P (D.split z)) :
    Represents M T (fun x => D.downObs M (P (D.upState M x))) z := by
  rw [represents_iff M T hz]
  intro n
  have he := (represents_iff _ _ (D.equilibrium_split M T hz) P).mp h n
  rw [D.obs_split M T hz,D.state_split M T hz] at he
  rw [← he,D.down_upObs M]
  exact ⟨fun i => (Restriction.ce_innerConfiguration M T
    ((PaperCE.equilibrium_iff M T).mp hz)).consumption_pos i n, ce_weight M T hz n⟩

theorem no_markov
    (hno : ∀ z, PaperCE.Equilibrium M T z → ¬ ∃ P, Represents M T P z) :
    ∀ w, PaperCE.Equilibrium (D.economy M) (D.tree M T) w →
      ¬ ∃ P, Represents (D.economy M) (D.tree M T) P w := by
  rintro w hw ⟨P,hP⟩
  have hz := D.equilibrium_recovered M T hw
  apply hno _ hz
  rw [← D.proportional M T hw] at hP
  exact ⟨_,D.represents_descent M T hz hP⟩

end Division
end MarkovEquilibrium.Cloning
