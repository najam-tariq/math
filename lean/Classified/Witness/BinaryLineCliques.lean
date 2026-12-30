module

public import Witness.BinaryRootEdges

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise
namespace HS.AlmostSimple.BinaryGeometry

open BinaryRankOne
variable {n : ℕ}

theorem third (hn : 3≤n) (i j : Fin n) : ∃ k : Fin n, i≠k ∧ j≠k := by
  let s := ({i,j} : Finset (Fin n))
  have hcard : s.card≤2 := (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card<(Finset.univ : Finset (Fin n)).card by simp; omega)
  simp only [s,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  exact ⟨k,Ne.symm hk.1,Ne.symm hk.2⟩

abbrev Labels (n : ℕ) := Fin n → Fin n → V n
def Rows (u : Labels n) (i : Fin n) : Prop :=
  ∀ j k, i≠j → i≠k → u i j=u i k

def Oriented (u v : Labels n) : Prop :=
  (∀ i, Rows u i) ∧ ∀ j, Rows (Function.swap v) j

structure Labelling (f : MulAut (BinarySL n)) (u v : Labels n) : Prop where
  rank : ∀ i j (h : i≠j), Edge (f (gen i j h)) (u i j) (v i j)

theorem label_exists (hn : 3≤n) (f : MulAut (BinarySL n)) :
    ∃ u v, Labelling f u v := by
  classical
  have h (i j : Fin n) : ∃ a b : V n, ∀ h : i≠j, Edge (f (gen i j h)) a b := by
    by_cases he : i=j
    · exact ⟨0,0,fun h => (h he).elim⟩
    obtain ⟨a,b,ha,hb,h0,hval⟩ := gen_rank hn f i j he
    exact ⟨a,b,fun _ => ⟨ha,hb,h0,hval⟩⟩
  choose u v he using h
  exact ⟨u,v,⟨he⟩⟩

variable {f : MulAut (BinarySL n)} {u v : Labels n}

theorem Labelling.swap (h : Labelling f u v) :
    Labelling (f * graph n) (Function.swap u) (Function.swap v) := by
  constructor
  intro i j hij
  rw [MulAut.mul_apply,graph_gen]
  exact h.rank j i hij.symm

theorem Labelling.row_cases (h : Labelling f u v) (hn : 3≤n) (i : Fin n) :
    Rows u i ∨ Rows v i := by
  have hp (j k : Fin n) (hj : i≠j) (hk : i≠k) : u i j=u i k ∨ v i j=v i k := by
    by_cases hjk : j=k
    · subst k; exact Or.inl rfl
    have he : Commute (gen i j hj) (gen i k hk) := by
      unfold gen
      rw [←element_basis,←element_basis]
      apply rootGroup_commute (Pi.single i 1)
      · exact ⟨Pi.single j 1,by simp [hj],rfl⟩
      · exact ⟨Pi.single k 1,by simp [hk],rfl⟩
    apply (h.rank i j hj).share (h.rank i k hk) (he.map f)
    rw [←map_mul,row_conj i j k hj hk hjk]
    exact gen_rank hn (f*MulAut.conj (gen j k hjk)) i j hj
  by_cases hr : Rows u i
  · exact Or.inl hr
  unfold Rows at hr
  push Not at hr
  obtain ⟨a,b,ha,hb,hab⟩ := hr
  have hv := (hp a b ha hb).resolve_left hab
  have hh (j : Fin n) (hj : i≠j) : v i j=v i b := by
    rcases hp j a hj ha with h1|h1
    · exact (hp j b hj hb).resolve_left (fun h2 => hab (h1.symm.trans h2))
    · exact h1.trans hv
  exact Or.inr (fun j k hj hk => (hh j hj).trans (hh k hk).symm)

theorem Labelling.incompatible (h : Labelling f u v) (hn : 3≤n)
    {i j : Fin n} (hij : i≠j) :
    (Rows u i → ¬ Rows (Function.swap u) j) ∧ (Rows v i → ¬ Rows (Function.swap v) j) := by
  obtain ⟨k,hik,hjk⟩ := third hn i j
  have he : ¬Commute (f (gen i k hik)) (f (gen k j hjk.symm)) := by
    intro hc
    exact adjacent_not_commute i k j hik hij hjk.symm (f.injective (by rw [map_mul,map_mul,hc.eq]))
  have hx := h.rank i k hik
  have hy := h.rank k j hjk.symm
  constructor
  · intro hr hc
    have hu : u i k=u k j := (hr k j hik hij).trans (hc i k hij.symm hjk)
    rw [hu] at hx
    exact he (hx.comm_left hy)
  · intro hr hc
    have hv : v i k=v k j := (hr k j hik hij).trans (hc i k hij.symm hjk)
    rw [hv] at hx
    exact he (hx.comm_right hy)

#print axioms label_exists
#print axioms Labelling.row_cases
#print axioms Labelling.incompatible

end HS.AlmostSimple.BinaryGeometry
