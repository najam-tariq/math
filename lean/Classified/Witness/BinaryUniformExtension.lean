module

public import Witness.BinaryUniformDegree
public import Witness.ClassicalTailLinearLarge

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise
namespace HS.AlmostSimple.BinaryGeometry

open BinaryRankOne
variable {n : ℕ}

variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]

omit [Finite G] in
theorem quotient_dvd_two (hn : 3≤n) (e : N ≃* PSL(n,ZMod 2))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) :
    Nat.card (G ⧸ N) ∣ 2 := by
  have h := quotient_card_dvd_outer N hC
  rwa [Nat.card_congr (outerAutCongr e).toEquiv,psl_binary_outer_card hn] at h

omit [Finite G] [N.Normal] in
theorem proper_index (hn : 3≤n) (e : N ≃* PSL(n,ZMod 2))
    (H : Subgroup N) (hH : H≠⊤) : 2^(n-1) ≤ H.index := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  let f := e.trans (binaryPslEquivSL (by omega))
  have he := H.index_map_equiv f
  have hp : H.map f.toMonoidHom ≠ ⊤ := by
    intro hh
    exact hH (Subgroup.index_eq_one.mp (he.symm.trans (Subgroup.index_eq_one.mpr hh)))
  rw [←he,show k+3-1=k+2 by omega]
  exact index_ge _ hp

theorem binary_bucket_extension (hn : 3≤n) (e : N ≃* PSL(n,ZMod 2))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1)
    (r : BucketRow) (hr : r.Checks)
    (hsize : (∏ i : Fin n, ((2:ℕ)^n-2^i.val))=r.size)
    (hmin : r.minIndex ≤ 2^(n-1)) (hout : r.outer=2) : CosetIndexRepetition G := by
  have hd := quotient_dvd_two N hn e hC
  have hQ : CosetIndexRepetition (G ⧸ N) :=
    cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two (k := 1) (by simpa using hd)
  refine r.checked_extension N hr ?_ (fun H hH => hmin.trans (proper_index N hn e H hH))
    (hout.symm ▸ hd) hQ
  rw [Nat.card_congr (e.trans (binaryPslEquivSL (by omega))).toEquiv,binarySl_card,hsize]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binary_seven_to_ten (hn : 7≤n) (hn' : n≤10) (e : N ≃* PSL(n,ZMod 2))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  rcases (show n=7 ∨ n=8 ∨ n=9 ∨ n=10 by omega) with rfl|rfl|rfl|rfl
  · exact binary_bucket_extension N (by decide) e hC tailL7_2 tailL7_2_checked
      (by decide +kernel) (by decide) rfl
  · exact binary_bucket_extension N (by decide) e hC tailL8_2 tailL8_2_checked
      (by decide +kernel) (by decide) rfl
  · exact binary_bucket_extension N (by decide) e hC tailL9_2 tailL9_2_checked
      (by decide +kernel) (by decide) rfl
  · exact binary_bucket_extension N (by decide) e hC tailL10_2 tailL10_2_checked
      (by decide +kernel) (by decide) rfl

#print axioms quotient_dvd_two
#print axioms proper_index
#print axioms binary_bucket_extension
#print axioms binary_seven_to_ten

end HS.AlmostSimple.BinaryGeometry
