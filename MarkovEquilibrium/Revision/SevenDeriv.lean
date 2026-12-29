import MarkovEquilibrium.Revision.SevenRun

/-! Differentiating the two return schedules. All inverse functions below
are local, on neighborhoods of strictly positive arguments. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven
open Model Shock Filter Topology
set_option maxHeartbeats 2400000

def m' (s : Shock) (x : ℝ) := κ s * (3 * (1 + u s * x)^2 * u s)
def A' (s : Shock) (x : ℝ) (v : ℝ := 0) :=
  (m' s x * x^3 - m s x * (3 * x^2)) / (x^3)^2 * (C s x false - floor v s false) +
  m s x / x^3 * ((u s * (1 + u s * x) - u s * x * u s) / (1 + u s * x)^2)
def B' (s : Shock) (x : ℝ) :=
  m' s x * (C s x true - floor 0 s true) + m s x * (-u s / (1 + u s * x)^2)

lemma dt (s : Shock) (x : ℝ) :
    HasStrictDerivAt (fun t => 1 + u s * t) (u s) x := by
  simpa using (hasStrictDerivAt_const x (1:ℝ)).add ((hasStrictDerivAt_id x).const_mul (u s))

lemma dm (s : Shock) (x : ℝ) : HasStrictDerivAt (m s) (m' s x) x := by
  simpa [m,m',Function.comp_def] using
    ((hasStrictDerivAt_pow 3 (1 + u s * x)).comp x (dt s x)).const_mul (κ s)

lemma dA (s : Shock) {x : ℝ} (hx : 0 < x) (v : ℝ := 0) :
    HasStrictDerivAt (fun t => A s t v) (A' s x v) x := by
  have hu := (add_pos one_pos (mul_pos (u_pos s) hx)).ne'
  have hi : HasStrictDerivAt (fun t => u s * t) (u s) x := by
    simpa using (hasStrictDerivAt_id x).const_mul (u s)
  simpa [A,A',C] using ((dm s x).div (hasStrictDerivAt_pow 3 x) (pow_pos hx _).ne').mul
    ((hi.div (dt s x) hu).sub (hasStrictDerivAt_const x (floor v s false)))

lemma dB (s : Shock) {x : ℝ} (hx : 0 < x) : HasStrictDerivAt (B s) (B' s x) x := by
  have hu := (add_pos one_pos (mul_pos (u_pos s) hx)).ne'
  change HasStrictDerivAt (fun t => B s t) (B' s x) x
  simpa [B,B',C] using (dm s x).mul
    (((hasStrictDerivAt_const x (1:ℝ)).div (dt s x) hu).sub
      (hasStrictDerivAt_const x (floor 0 s true)))

def φ' (x : ℝ) := A' a x + α * A' c x
def σ' (x : ℝ) := (B' a x + α * B' c x) / (1 - 9/10 * P a a)
lemma dφ {x : ℝ} (hx : 0 < x) : HasStrictDerivAt φ (φ' x) x :=
  (dA a hx).add ((dA c hx).const_mul α)

lemma dσ {x : ℝ} (hx : 0 < x) : HasStrictDerivAt σ (σ' x) x := by
  have hp : (1 - 9/10 * P a a) ≠ 0 := by norm_num [P]
  simpa [σ, σ', div_eq_mul_inv] using
    ((dB a hx).add ((dB c hx).const_mul α)).mul (hasStrictDerivAt_const x (1 - 9/10 * P a a)⁻¹)

end MarkovEquilibrium.Revision.Seven
