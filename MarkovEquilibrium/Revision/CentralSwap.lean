import MarkovEquilibrium.Revision.CentralExtension
/-! Appendix C.2. Symmetry of the problem and its constraints. -/
noncomputable section
open scoped Topology
open Set Filter Real Classical
namespace MarkovEquilibrium.Revision.Central
open Sweep TwoAcyclic
universe u
variable {S : Type u} [Fintype S]

theorem Good.swap {v w : ℝ → ℝ} (g : Good v w) :
    Good (fun k => w (-k)) (fun k => v (-k)) := by
  have j (k : ℝ) : J (fun t => w (-t)) (fun t => v (-t)) k = H v w (-k) :=
    add_comm _ _
  have h (k : ℝ) : H (fun t => w (-t)) (fun t => v (-t)) k = J v w (-k) := by
    simp only [H,J,neg_neg,add_comm]
  refine ⟨g.cw.comp continuous_neg,g.cv.comp continuous_neg,?_,?_,?_,?_,
    fun x y hxy => g.mw _ _ (neg_lt_neg hxy),
    fun x y hxy => g.mv _ _ (neg_lt_neg hxy),?_,?_,?_⟩
  · obtain ⟨B,hB⟩ := g.bw
    exact ⟨B,fun k => hB _⟩
  · obtain ⟨B,hB⟩ := g.bv
    exact ⟨B,fun k => hB _⟩
  · intro M
    obtain ⟨k,hk⟩ := g.lw M
    exact ⟨-k,by simpa using hk⟩
  · intro M
    obtain ⟨k,hk⟩ := g.lv M
    exact ⟨-k,by simpa using hk⟩
  · intro k
    rw [j,H_eq]
    exact mul_pos (exp_pos _) (g.pos _)
  · intro x y hxy
    rw [j,j]
    exact g.up (neg_lt_neg hxy)
  · intro x y hxy
    rw [h,h]
    exact g.down (neg_lt_neg hxy)

def Problem.swap (p : Problem S) : Problem S :=
  ⟨p.q,fun i k => p.w i (-k),fun i k => p.v i (-k),fun i => (p.good i).swap⟩

def Rule.swap (r : Rule S) : Rule S :=
  ⟨fun i k => -r.L i (-k),fun i k => r.Y i (-k),fun i k => r.X i (-k)⟩

variable {p : Problem S} {l a : ℝ} {r : Rule S}

theorem Valid.swap {D E : Set ℝ} (h : Valid p D r)
    (e : ∀ k, k ∈ E ↔ -k ∈ D) : Valid p.swap E r.swap := by
  refine ⟨?_,?_,?_,fun i k hk => h.y i _ ((e _).mp hk),fun i k hk => h.x i _ ((e _).mp hk),
    ?_,?_,?_,?_,?_⟩
  · intro i k hk
    rw [e]
    simpa only [Rule.swap,neg_neg] using h.maps i ((e k).mp hk)
  · intro i x hx y hy hxy
    exact neg_le_neg (h.mono i ((e y).mp hy) ((e x).mp hx) (neg_le_neg hxy))
  · obtain ⟨F,hF⟩ := h.reach
    refine ⟨F.image Neg.neg,fun i k hk => ?_⟩
    rcases hF i _ ((e k).mp hk) with he|he
    · left; simp only [Rule.swap,he,neg_neg]
    · exact Or.inr (Finset.mem_image.mpr ⟨_,he,rfl⟩)
  · intro i k hk hu
    exact h.fall i _ ((e k).mp hk) (by simp only [Rule.swap] at hu; linarith)
  · intro i k hk hd
    exact h.rise i _ ((e k).mp hk) (by simp only [Rule.swap] at hd; linarith)
  · intro i k hk
    simpa only [Rule.swap,Problem.swap,neg_neg] using h.recY i _ ((e k).mp hk)
  · intro i k hk
    simpa only [Rule.swap,Problem.swap,neg_neg] using h.recX i _ ((e k).mp hk)
  · intro i k hk
    simp only [Rule.swap,neg_neg,h.idem i _ ((e k).mp hk)]

theorem neg_clamp {x y : ℝ} (h : x ≤ y) (k : ℝ) :
    -clamp x y (-k) = clamp (-y) (-x) k := by
  rcases le_total (-k) x with e|e
  · have e' : -x ≤ k := by linarith
    rw [clamp,max_eq_left ((min_le_right _ _).trans e),clamp,min_eq_left e',
      max_eq_right (neg_le_neg h)]
  rcases le_total y (-k) with f|f
  · have f' : k ≤ -y := by linarith
    rw [clamp,min_eq_left f,max_eq_right h,clamp,max_eq_left ((min_le_right _ _).trans f')]
  rw [clamp_fixed ⟨e,f⟩,neg_neg,clamp_fixed ⟨by linarith,by linarith⟩]

theorem Middle.swap (m : Middle p l a r) : Middle p.swap (-a) (-l) r.swap := by
  refine ⟨neg_le_neg m.le,m.valid.swap (fun k => ?_),?_,?_,?_⟩
  · simp only [mem_Icc,neg_le,le_neg,and_comm]
  · simpa only [Rule.swap,neg_neg] using m.right
  · simpa only [Rule.swap,neg_neg] using m.left
  · intro i
    obtain ⟨x,y,hx,hxy,hy,hr⟩ := m.intervals i
    refine ⟨-y,-x,neg_le_neg hy,neg_le_neg hxy,neg_le_neg hx,fun k hk => ?_⟩
    have hk' : -k ∈ Icc l a := ⟨by linarith [hk.2],by linarith [hk.1]⟩
    simp only [Rule.swap,hr _ hk',neg_clamp hxy]

def both (l a : ℝ) (T U : S → Prop) (r : Rule S) (d : Rule {s // T s})
    (e : Rule {s // U s}) : Rule S := (glue (-a) U (glue l T r d).swap e).swap


theorem Valid.replace {D : Set ℝ} {b : Rule S} (h : Valid p D r)
    (eq : ∀ i k, k ∈ D → b.L i k = r.L i k ∧ b.X i k = r.X i k ∧ b.Y i k = r.Y i k) :
    Valid p D b := by
  have e i k hk := (eq i k hk).1
  have x i k hk := (eq i k hk).2.1
  have y i k hk := (eq i k hk).2.2
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i k hk
    rw [e i k hk]
    exact h.maps i hk
  · intro i k hk j hj hkj
    rw [e i k hk,e i j hj]
    exact h.mono i hk hj hkj
  · obtain ⟨F,hF⟩ := h.reach
    refine ⟨F,fun i k hk => ?_⟩
    rw [e i k hk]; exact hF i k hk
  · intro i k hk
    rw [x i k hk]; exact h.x i k hk
  · intro i k hk
    rw [y i k hk]; exact h.y i k hk
  · intro i k hk
    rw [e i k hk,x i k hk]; exact h.rise i k hk
  · intro i k hk
    rw [e i k hk,y i k hk]; exact h.fall i k hk
  · intro i k hk
    simp only [e i k hk,x i k hk,fun j => x j _ (h.maps i hk)]
    exact h.recX i k hk
  · intro i k hk
    simp only [e i k hk,y i k hk,fun j => y j _ (h.maps i hk)]
    exact h.recY i k hk
  · intro i k hk
    rw [e i k hk,e _ _ (h.maps i hk)]
    exact h.idem i _ hk

theorem Valid.union (h : Valid p (Iic a) r) (g : Valid p (Ici l) r) (hla : l ≤ a) :
    Valid p univ r := by
  have cover {P : ℝ → Prop} (k : ℝ) (u : ∀ k ∈ Iic a, P k) (v : ∀ k ∈ Ici l, P k) :
      P k := (le_total k a).elim (u k) (fun h => v k (hla.trans h))
  refine ⟨fun _ _ _ => mem_univ _,?_,?_,fun i k _ => cover k (h.x i) (g.x i),
    fun i k _ => cover k (h.y i) (g.y i),fun i k _ => cover k (h.rise i) (g.rise i),
    fun i k _ => cover k (h.fall i) (g.fall i),fun i k _ => cover k (h.recX i) (g.recX i),
    fun i k _ => cover k (h.recY i) (g.recY i),fun i k _ => cover k (h.idem i) (g.idem i)⟩
  · intro i x _ y _ hxy
    rcases le_total y a with hy|hy
    · exact h.mono i (hxy.trans hy) hy hxy
    rcases le_total x a with hx|hx
    · exact (h.mono i hx (mem_Iic.mpr le_rfl) hx).trans (g.mono i hla (hla.trans hy) hy)
    exact g.mono i (hla.trans hx) (hla.trans hy) hxy
  · obtain ⟨F,hF⟩ := h.reach
    obtain ⟨G,hG⟩ := g.reach
    refine ⟨F ∪ G,fun i k _ => ?_⟩
    rcases le_total k a with hk|hk
    · exact (hF i k hk).imp_right (fun e => Finset.mem_union.mpr (.inl e))
    exact (hG i k (hla.trans hk)).imp_right (fun e => Finset.mem_union.mpr (.inr e))


@[simp] theorem Problem.swap_swap (p : Problem S) : p.swap.swap = p := by
  cases p
  simp only [swap,neg_neg]

theorem sides {T : S → Prop} {d : Rule {s // T s}} {U : S → Prop} {e : Rule {s // U s}}
    (m : Middle p l a r) (hd : Lower p l r T d) (he : Lower p.swap (-a) r.swap U e) :
    Valid p univ (both l a T U r d e) := by
  have right : Valid p.swap.swap (Ici l) (glue (-a) U r.swap e).swap :=
    (glued m.swap he).swap (fun k => by simp)
  rw [Problem.swap_swap] at right
  refine Valid.union ((glued m hd).replace ?_) (right.replace ?_) m.le
  · intro i k hk
    simp only [both,Rule.swap,glue,paste_upper _ _ _ _ (neg_le_neg (mem_Iic.mp hk)),neg_neg,
      and_self]
  · intro i k hk
    simp only [both,Rule.swap,glue,paste,neg_neg,if_neg (not_lt.mpr (mem_Ici.mp hk)),
      if_neg (not_lt.mpr m.le), and_self]

end MarkovEquilibrium.Revision.Central
