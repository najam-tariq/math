import NT.Combinatorics.DickeyRosenberg.Trees

namespace DickeyRosenberg
open Set

def used (A : Set Position) (f : Position → ℕ) : Set ℕ :=
  f '' A

abbrev Filled (A : Tree) (cap : ℕ) (S : Set ℕ) :=
  { f : Position → ℕ // Filling A.positions cap f ∧ used A.positions f = S }

def Dominates (A B : Tree) : Prop :=
  ∀ cap : ℕ, ∀ S : Set ℕ, Nonempty (Filled A cap S ↪ Filled B cap S)

notation:50 A " ≼ₕ " B:51 => Dominates A B

theorem dominates_refl (A : Tree) : A ≼ₕ A := fun _ _ => ⟨Function.Embedding.refl _⟩
theorem dominates_trans {A B C : Tree} (h₁ : A ≼ₕ B) (h₂ : B ≼ₕ C) : A ≼ₕ C :=
  fun cap S => ⟨(h₁ cap S).some.trans (h₂ cap S).some⟩

namespace Filling

theorem bound {A : Set Position} {cap : ℕ} {f : Position → ℕ}
    (hA : Closed A) (h : Filling A cap f) {p : Position} (hp : p∈A) : f p<cap := by
  induction p with
  | nil => exact h.root hp
  | cons b p ih => exact (h.edge b p hp).trans (ih (hA hp))

theorem used_nonzero {A : Set Position} {cap : ℕ} {f : Position → ℕ}
    (h : Filling A cap f) {j : ℕ} : j∈used A f ↔ j≠0 ∧ ∃ p, f p=j := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(h.pos p hp).ne',p,rfl⟩
  · rintro ⟨hn,p,hp⟩
    by_cases ha : p∈A
    · exact ⟨p,ha,hp⟩
    · exact (hn (hp.symm.trans (h.zero p ha))).elim

end Filling

def limb (f : Position → ℕ) (bit : Bool) : Position → ℕ := fun p => f (p++[bit])

def graft (z : ℕ) (f g : Position → ℕ) : Position → ℕ := fun p =>
  match p.reverse with
  | [] => z
  | false::q => f q.reverse
  | true::q => g q.reverse

@[simp] theorem graft_root (z : ℕ) (f g : Position → ℕ) : graft z f g []=z := rfl
@[simp] theorem graft_false (z : ℕ) (f g : Position → ℕ) (p : Position) :
    graft z f g (p++[false]) = f p := by simp [graft]
@[simp] theorem graft_true (z : ℕ) (f g : Position → ℕ) (p : Position) :
    graft z f g (p++[true]) = g p := by simp [graft]

theorem graft_of_limbs (f : Position → ℕ) : graft (f []) (limb f false) (limb f true) = f := by
  funext p
  exact Tree.cases_position (P := fun p => graft (f []) (limb f false) (limb f true) p=f p)
    (by simp) (fun p => by simp [limb]) (fun p => by simp [limb]) p

theorem split_filling {A B : Tree} {cap : ℕ} {f : Position → ℕ}
    (hf : Filling (Tree.fork A B).positions cap f) :
    0 < f [] ∧ f [] < cap ∧
    Filling A.positions (f []) (limb f false) ∧ Filling B.positions (f []) (limb f true) := by
  refine ⟨hf.pos [] (by simp), hf.root (by simp), ⟨?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_⟩⟩
  · intro p h; exact hf.zero _ (by simpa using h)
  · intro p h; exact hf.pos _ (by simpa using h)
  · intro h; exact hf.edge false [] ((Tree.mem_fork_false A B []).2 h)
  · intro bit p h
    exact hf.edge bit (p++[false]) ((Tree.mem_fork_false A B (bit::p)).2 h)
  · intro p h; exact hf.zero _ (by simpa using h)
  · intro p h; exact hf.pos _ (by simpa using h)
  · intro h; exact hf.edge true [] ((Tree.mem_fork_true A B []).2 h)
  · intro bit p h
    exact hf.edge bit (p++[true]) ((Tree.mem_fork_true A B (bit::p)).2 h)

theorem graft_filling {A B : Tree} {cap z : ℕ} {f g : Position → ℕ}
    (h₀ : 0<z) (h₁ : z<cap) (hf : Filling A.positions z f) (hg : Filling B.positions z g) :
    Filling (Tree.fork A B).positions cap (graft z f g) := by
  constructor
  · apply Tree.cases_position
    · simp
    · intro p h; simpa using hf.zero p (by simpa using h)
    · intro p h; simpa using hg.zero p (by simpa using h)
  · apply Tree.cases_position
    · simp [h₀]
    · intro p h; simpa using hf.pos p (by simpa using h)
    · intro p h; simpa using hg.pos p (by simpa using h)
  · simpa using h₁
  · intro b
    apply Tree.cases_position
    · cases b
      · intro h
        change [false]∈_ at h
        simpa using hf.root ((Tree.mem_fork_false A B []).1 h)
      · intro h
        change [true]∈_ at h
        simpa using hg.root ((Tree.mem_fork_true A B []).1 h)
    · intro p h
      change (b::p)++[false] ∈ _ at h
      change graft z f g ((b::p)++[false]) < graft z f g (p++[false])
      simp only [graft_false]
      exact hf.edge b p ((Tree.mem_fork_false A B (b::p)).1 h)
    · intro p h
      change (b::p)++[true] ∈ _ at h
      change graft z f g ((b::p)++[true]) < graft z f g (p++[true])
      simp only [graft_true]
      exact hg.edge b p ((Tree.mem_fork_true A B (b::p)).1 h)

theorem used_graft (A B : Tree) (z : ℕ) (f g : Position → ℕ) :
    used (Tree.fork A B).positions (graft z f g) =
      {z} ∪ used A.positions f ∪ used B.positions g := by
  ext j
  constructor
  · rintro ⟨p,hp,rfl⟩
    revert hp
    refine Tree.cases_position (P := fun p => p ∈ (Tree.fork A B).positions →
      graft z f g p ∈ {z} ∪ used A.positions f ∪ used B.positions g) ?_ ?_ ?_ p
    · intro _; exact Or.inl (Or.inl rfl)
    · intro q hq; exact Or.inl (Or.inr ⟨q, (Tree.mem_fork_false ..).1 hq, by simp⟩)
    · intro q hq; exact Or.inr ⟨q,(Tree.mem_fork_true ..).1 hq,by simp⟩
  · rintro ((hr | ⟨p,hp,rfl⟩) | ⟨p,hp,rfl⟩)
    · exact ⟨[],by simp,hr.symm⟩
    · exact ⟨p++[false],by simpa,by simp⟩
    · exact ⟨p++[true],by simpa,by simp⟩

theorem used_fork (A B : Tree) (f : Position → ℕ) :
    used (Tree.fork A B).positions f =
      {f []} ∪ used A.positions (limb f false) ∪ used B.positions (limb f true) := by
  have h := used_graft A B (f []) (limb f false) (limb f true)
  rwa [graft_of_limbs] at h

theorem used_polarized {A B : Tree} {f : Pair} {u v : ℕ} (hvu : v≤u)
    (hL : Filling A.positions u f.left) (hR : Filling B.positions v f.right) :
    used (A.join B).positions (f.polarize A.positions B.positions).left ∪
      used (A.meet B).positions (f.polarize A.positions B.positions).right =
    used A.positions f.left ∪ used B.positions f.right := by
  obtain ⟨hL',hR'⟩ := Pair.polarized_valid A.closed B.closed hvu hL hR
  simp only [Tree.positions_join,Tree.positions_meet]
  ext j
  simp only [mem_union, hL'.used_nonzero,hR'.used_nonzero,hL.used_nonzero,hR.used_nonzero]
  constructor
  · rintro (⟨hj,p,hp⟩ | ⟨hj,p,hp⟩) <;>
      rcases Pair.polarized_values hL hR p with h|h
    · exact Or.inl ⟨hj,p,h.1.symm.trans hp⟩
    · exact Or.inr ⟨hj,p,h.1.symm.trans hp⟩
    · exact Or.inr ⟨hj,p,h.2.symm.trans hp⟩
    · exact Or.inl ⟨hj,p,h.2.symm.trans hp⟩
  · rintro (⟨hj,p,hp⟩ | ⟨hj,p,hp⟩) <;>
      rcases Pair.polarized_values hL hR p with h|h
    · exact Or.inl ⟨hj,p,h.1.trans hp⟩
    · exact Or.inr ⟨hj,p,h.2.trans hp⟩
    · exact Or.inr ⟨hj,p,h.2.trans hp⟩
    · exact Or.inl ⟨hj,p,h.1.trans hp⟩

end DickeyRosenberg
