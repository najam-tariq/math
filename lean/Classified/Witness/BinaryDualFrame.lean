module

public import Witness.BinaryLineCliques

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise
namespace HS.AlmostSimple.BinaryGeometry

open BinaryRankOne
variable {n : ℕ}

variable {f : MulAut (BinarySL n)} {u v : Labels n}

theorem Labelling.orient (h : Labelling f u v) (hn : 3≤n)
    (i : Fin n) (hi : Rows u i) : Oriented u v := by
  have hrows (k : Fin n) : Rows u k := by
    obtain ⟨j,hij,hkj⟩ := third hn i k
    have hc := (h.swap.row_cases hn j).resolve_left ((h.incompatible hn hij).1 hi)
    exact (h.row_cases hn k).resolve_right fun hk => (h.incompatible hn hkj).2 hk hc
  refine ⟨hrows,fun j => ?_⟩
  obtain ⟨k,hjk,_⟩ := third hn j j
  exact (h.swap.row_cases hn j).resolve_left ((h.incompatible hn hjk.symm).1 (hrows k))

theorem Labelling.orient_or_swap (h : Labelling f u v) (hn : 3≤n) :
    Oriented u v ∨ Oriented (Function.swap u) (Function.swap v) := by
  rcases h.row_cases hn (lo hn) with hl|hl
  · exact Or.inl (h.orient hn _ hl)
  · have hh := (h.swap.row_cases hn (hi hn)).resolve_right ((h.incompatible hn (ends hn).ne).2 hl)
    exact Or.inr (h.swap.orient hn _ hh)

structure DualFrame (f : MulAut (BinarySL n)) (a b : Fin n → V n) : Prop where
  action : ∀ i j (h : i≠j), Edge (f (gen i j h)) (a i) (b j)
  dual : ∀ i j, b i ⬝ᵥ a j = if i=j then 1 else 0

theorem Labelling.frame (h : Labelling f u v) (hn : 3≤n) (ho : Oriented u v) :
    ∃ a b, DualFrame f a b := by
  choose r hr using (show ∀ i : Fin n, ∃ j, i≠j from fun i => by
    obtain ⟨j,hj,_⟩ := third hn i i
    exact ⟨j,hj⟩)
  let a := fun i => u i (r i)
  let b := fun i => v (r i) i
  have act (i j : Fin n) (hij : i≠j) : Edge (f (gen i j hij)) (a i) (b j) := by
    have he := h.rank i j hij
    have hu : u i j=a i := ho.1 i j (r i) hij (hr i)
    have hv : v i j=b j := ho.2 j i (r j) hij.symm (hr j)
    rwa [hu,hv] at he
  refine ⟨a,b,⟨act,?_⟩⟩
  intro i j
  split
  · subst j
    obtain ⟨k,hik,hrk⟩ := third hn i (r i)
    apply (vec_bits _).resolve_left
    intro hz
    have hc := (act (r i) i (hr i).symm).comm_orth (act i k hik) hz (act _ _ hrk).orth
    apply adjacent_not_commute (r i) i k (hr i).symm hrk hik
    exact f.injective (by rw [map_mul,map_mul,hc.eq])
  · rename_i hne
    exact (act j i (Ne.symm hne)).orth

/-- The left factors are the columns of an invertible binary matrix,
and the right factors are exactly the rows of its inverse. -/
theorem DualFrame.matrix {a b : Fin n → V n} (h : DualFrame f a b) :
    ∃ g : BinarySL n, (∀ i j, g.val i j=a j i) ∧ (∀ i j, (g⁻¹).val i j=b i j) := by
  let A : Mat n := Matrix.of (fun i j => a j i)
  let B : Mat n := Matrix.of b
  have hr : B*A=1 := by
    ext i j
    rw [Matrix.one_apply]
    exact h.dual i j
  have hdet : A.det=1 :=
    (by decide : ∀ x : K, x≠0 → x=1) _ (Matrix.isUnit_det_of_left_inverse hr).ne_zero
  let g : BinarySL n := ⟨A,hdet⟩
  have he : (g⁻¹).val=B := by
    calc
      _ = (B*A)*(g⁻¹).val := by rw [hr,Matrix.one_mul]
      _ = B := by rw [Matrix.mul_assoc,show A*(g⁻¹).val=1 from raw_mul_inv g,Matrix.mul_one]
  exact ⟨g,fun _ _ => rfl,fun i j => congrArg (fun M : Mat n => M i j) he⟩

#print axioms Labelling.orient_or_swap
#print axioms Labelling.frame
#print axioms DualFrame.matrix

end HS.AlmostSimple.BinaryGeometry
