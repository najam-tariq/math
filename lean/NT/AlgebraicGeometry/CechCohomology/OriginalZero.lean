import NT.AlgebraicGeometry.CechCohomology.ActualWindows

open Set
open scoped Classical

namespace SerreFAC
noncomputable section

open Cech Block

variable {I : Type} [LinearOrder I]

abbrev OriginalLocalIndex := WithTop (WithTop (WithTop (Fin 0)))

def originalTag (e : Edge I) : OriginalLocalIndex → Sum I (Edge I)
  | none => .inr e
  | some none => .inl e.hi
  | some (some none) => .inl e.lo
  | some (some (some j)) => Fin.elim0 j

theorem originalTag_injective (e : Edge I) : Function.Injective (originalTag e) := by
  intro a b h
  rcases a with _ | (_ | (_ | a)) <;> rcases b with _ | (_ | (_ | b)) <;>
    first | exact Fin.elim0 a | exact Fin.elim0 b | simp_all [originalTag,e.ordered.ne,e.ordered.ne']

theorem originalTag_null (e : Edge I) :
    ∀ j∉range (originalTag e),
      Disjoint (pullCover (PairSpace.point e) (original Block.regions) j) univ := by
  intro j hj
  apply Set.disjoint_left.mpr
  intro x hx _
  rcases j with a | f
  · change PairSpace.point e x ∈ PairSpace.originalApex a at hx
    obtain h|h := incident_of_side (PairSpace.point_mem_original.mp hx)
    · subst a; exact hj ⟨some (some none),rfl⟩
    · subst a; exact hj ⟨some none,rfl⟩
  · change PairSpace.point e x ∈ PairSpace.whole f at hx
    have h := PairSpace.point_mem_whole.mp hx
    subst f
    exact hj ⟨none,rfl⟩

def originalBlockFamily : OriginalLocalIndex → Set Cylinder :=
  added (added (added (fun j : Fin 0 => Fin.elim0 j) Block.Bplus) Block.Cplus) univ

theorem original_local_family (e : Edge I) :
    pullCover (PairSpace.point e) (original Block.regions) ∘ originalTag e = originalBlockFamily := by
  funext j
  rcases j with _ | (_ | (_ | j))
  · change PairSpace.point (D := Block.regions) e ⁻¹' PairSpace.whole e=univ
    exact pull_whole e
  · change pullCover (PairSpace.point e) (original Block.regions) (Sum.inl e.hi)=Block.Cplus
    exact (pull_original_apex e.hi e).trans (onSide_hi _ _ e)
  · change pullCover (PairSpace.point e) (original Block.regions) (Sum.inl e.lo)=Block.Bplus
    exact (pull_original_apex e.lo e).trans (onSide_lo _ _ e)
  · exact Fin.elim0 j

theorem original_local_exact (O : OrderComparison) [LinearOrder (Sum I (Edge I))]
    (e : Edge I) (n : ℕ) : AllExact (original Block.regions) (PairSpace.whole e) n := by
  have hs : PairSpace.whole (D := Block.regions) e ⊆ range (PairSpace.point e) := by
    rw [PairSpace.point_range]
  have H := embedding_exact (PairSpace.point_embedding e).toIsEmbedding
    (U := original Block.regions) hs n
  rw [pull_whole] at H
  have K := indices_exact_any_order O (originalTag e) (originalTag_injective e)
    (originalTag_null e) n
  rw [original_local_family] at K
  exact H.mpr (K.mpr (added_full_exact n))

theorem original_exact_high (O : OrderComparison) [LinearOrder (Sum I (Edge I))]
    (n : ℕ) : AllExact (original Block.regions : Sum I (Edge I) → Set (Space I)) univ (n+1) := by
  have hu (k : ℕ) (t : Tuple (Sum I (Edge I)) (k+1)) :
      ∀ x∈domain (original Block.regions) t∩univ, ∃ e, x∈PairSpace.whole e :=
    tuples_covered (original Block.regions)
      (fun h h' => (original_apex_unique h).trans (original_apex_unique h').symm) univ t
  exact exact_by_blocks whole_pieces (hu n) (hu (n+1))
    (fun e => by simpa only [univ_inter] using original_local_exact O e (n+1))

theorem original_degree_three_zero (O : OrderComparison) [LinearOrder (Sum I (Edge I))] :
    ∀ z : Hpos (original Block.regions : Sum I (Edge I) → Set (Space I)) univ 2, z=0 :=
  Hpos_trivial_iff.mpr (original_exact_high O 1)

#print axioms original_degree_three_zero

end
end SerreFAC
