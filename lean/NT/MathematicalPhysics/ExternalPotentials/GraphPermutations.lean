import NT.MathematicalPhysics.ExternalPotentials.GraphCovarianceClear
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange

namespace KontsevichExternal

open scoped BigOperators

variable {s : ℕ}

/-- Computable lists of face permutations, with no repeated list. -/
def facePermutations (s : ℕ) : List (List (Fin s)) := (List.finRange s).permutations'

def permWord (σ : Equiv.Perm (Fin s)) : List (Fin s) := List.ofFn σ

theorem permWords_complete :
    (((Finset.univ : Finset (Equiv.Perm (Fin s))).toList.map permWord)).Perm (facePermutations s) := by
  have hi : Function.Injective (permWord (s:=s)) := by
    intro f g h
    apply Equiv.ext
    exact congrFun (List.ofFn_injective h)
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _ |>.map hi)
    ((List.permutations_perm_permutations' _).nodup_iff.mp
      (List.nodup_permutations _ (List.nodup_finRange _)))).mpr
  intro l
  simp only [List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,List.mem_permutations']
  constructor
  · rintro ⟨σ,rfl⟩
    exact σ.ofFn_comp_perm id
  · intro h
    have hl : l.length=s := h.length_eq.trans (List.length_finRange)
    let f : Fin s → Fin s := fun i => l[i.val]'(by rw [hl]; exact i.isLt)
    have he : List.ofFn f=l := by
      apply List.ext_getElem
      · simp [hl]
      · intro i h₁ h₂
        simp [f]
    have hf : Function.Injective f := by
      apply List.nodup_ofFn.mp
      rw [he]
      exact h.nodup_iff.mpr (List.nodup_finRange _)
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),he⟩

theorem facePermutations_sum {R : Type*} [AddCommMonoid R] (F : List (Fin s) → R) :
    ((facePermutations s).map F).sum = ∑ σ : Equiv.Perm (Fin s), F (permWord σ) := by
  rw [← ((permWords_complete (s:=s)).map F).sum_eq,List.map_map,Finset.sum_map_toList]
  rfl

def permRead (h : 0<s) (p : List (Fin s)) (i : Fin s) : Fin s :=
  p[i.val]?.getD ⟨0,h⟩

@[simp] theorem permRead_word (h : 0<s) (σ : Equiv.Perm (Fin s)) (i : Fin s) :
    permRead h (permWord σ) i=σ i := by
  simp [permRead,permWord,i.isLt]

def decodeEdge {s : ℕ} (hs : 0<s) (e : ℕ) : CovarianceEdge s :=
  (⟨(e/5)%s,Nat.mod_lt _ hs⟩,⟨(e%5)%s,Nat.mod_lt _ hs⟩)

theorem decodeEdge_sorted (hs : 0<s) (hl : s≤5) (i j : Fin s) :
    decodeEdge hs (codeEdge i j) = if i.val≤j.val then (i,j) else (j,i) := by
  have dec (a b : Fin s) :
      (⟨((5*a.val+b.val)/5)%s,Nat.mod_lt _ hs⟩,
       ⟨((5*a.val+b.val)%5)%s,Nat.mod_lt _ hs⟩) =
      (a,b) := by
    have ha' : (5*a.val+b.val)/5=a.val := by have := b.isLt; omega
    have hb' : (5*a.val+b.val)%5=b.val := by have := b.isLt; omega
    simp [ha',hb',Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt]
  unfold decodeEdge codeEdge
  split
  · rename_i h
    rw [min_eq_left h,max_eq_right h]
    exact dec i j
  · rename_i h
    have h' := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [min_eq_right h',max_eq_left h']
    exact dec j i

theorem pairFactor_codeEdge (hs : 0<s) (hl : s≤5) (x : Fin s → ℂ) (i j : Fin s) :
    edgeRationalFactor x (decodeEdge hs (codeEdge i j))=edgeRationalFactor x (i,j) := by
  rw [decodeEdge_sorted hs hl]
  split
  · rfl
  · simp only [edgeRationalFactor,inversePairFactor]
    rw [add_comm (x j) (x i)]
    ring

def edgePermute (hs : 0<s) (p : List (Fin s)) (e : ℕ) : ℕ :=
  codeEdge (permRead hs p (decodeEdge hs e).1) (permRead hs p (decodeEdge hs e).2)

theorem pairFactor_edgePermute (hs : 0<s) (hl : s≤5) (x : Fin s → ℂ)
    (σ : Equiv.Perm (Fin s)) (e : ℕ) :
    edgeRationalFactor x (decodeEdge hs (edgePermute hs (permWord σ) e)) =
      edgeRationalFactor (x ∘ σ) (decodeEdge hs e) := by
  rw [edgePermute,permRead_word,permRead_word,pairFactor_codeEdge hs hl]
  rfl

#print axioms facePermutations_sum
#print axioms pairFactor_edgePermute

end KontsevichExternal
