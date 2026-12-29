import MarkovEquilibrium.Revision.Seven

/-! A path of every length at least six joins any ordered pair.
Paths are counted in transitions, so the matrix is primitive. -/
noncomputable section
namespace MarkovEquilibrium.Revision.Seven
open Model Shock

inductive Walk : Shock → Shock → ℕ → Prop
  | nil (s) : Walk s s 0
  | cons {s t u n} (h : 0 < P s t) (w : Walk t u n) : Walk s u (n+1)

lemma Walk.append {i j k : Shock} {m n : ℕ} (h : Walk i j m) (g : Walk j k n) :
    Walk i k (n+m) := by
  induction h with
  | nil => exact g
  | cons hi _ ih => exact .cons hi (ih g)

theorem primitive (i j : Shock) (n : ℕ) (hn : 6 ≤ n) : Walk i j n := by
  have self (k : ℕ) : Walk a a k := by
    induction k with
    | zero => exact .nil _
    | succ k ih => exact .cons (by norm_num [P]) ih
  have toA (s : Shock) : Walk s a 3 := by
    have wb (k : ℕ) : Walk b a (k+1) := .cons (by norm_num [P]) (self k)
    have wd (k : ℕ) : Walk d a (k+2) := .cons (by norm_num [P]) (wb k)
    have wg (k : ℕ) : Walk g a (k+1) := .cons (by norm_num [P]) (self k)
    have wf (k : ℕ) : Walk f a (k+2) := .cons (by norm_num [P]) (wg k)
    cases s
    · exact self 3
    · exact wb 2
    · exact .cons (by norm_num [P]) (wd 0)
    · exact wd 1
    · exact .cons (by norm_num [P]) (wf 0)
    · exact wf 1
    · exact wg 2
  have fromA (s : Shock) : Walk a s 3 := by
    have one (s : Shock) (h : 0 < P a s) : Walk a s 1 := .cons h (.nil _)
    have we := one e (by norm_num [P])
    have wd := one d (by norm_num [P])
    have wf : Walk a f 2 := we.append (.cons (by norm_num [P]) (.nil _))
    cases s
    · exact self 3
    · exact (self 1).append (wd.append (.cons (by norm_num [P]) (.nil _)))
    · exact (self 2).append (one c (by norm_num [P]))
    · exact (self 2).append wd
    · exact (self 2).append we
    · exact (self 1).append wf
    · exact wf.append (.cons (by norm_num [P]) (.nil _))
  have h := (toA i).append ((self (n-6)).append (fromA j))
  rwa [show 3+(n-6)+3 = n by omega] at h

end MarkovEquilibrium.Revision.Seven
