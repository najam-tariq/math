module

public import Witness.SocleOuter
public import Erdos274.KnownCases.Solvable.Step4

@[expose] public section

open scoped Pointwise

namespace HS.AlmostSimple

/-- Translate the archive's unique-membership partition predicate to the
literal pairwise disjoint coset cover in Menon's formalization. -/
def toMenonCover {G : Type} [Group G] {n : ℕ}
    (H : Fin n → Subgroup G) (g : Fin n → G)
    (hp : ∀ x : G, ∃! i : Fin n, (g i)⁻¹ * x ∈ H i) :
    Erdos274.Group.ExactCovering G (Fin n) := by
  have hMem (i : Fin n) (x : G) :
      x ∈ g i • (H i : Set G) ↔ (g i)⁻¹ * x ∈ H i := by
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa [smul_eq_mul, ← mul_assoc] using hy
    · intro hx
      exact ⟨(g i)⁻¹ * x,hx,by simp [smul_eq_mul]⟩
  refine ⟨H,g,fun i => ⟨1,(H i).one_mem⟩,?_,?_⟩
  · intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    obtain ⟨k,_,hk⟩ := hp x
    exact hij ((hk i ((hMem i x).mp hi)).trans (hk j ((hMem j x).mp hj)).symm)
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := (hp x).exists
    exact Set.mem_iUnion.mpr ⟨i,(hMem i x).mpr hi⟩

/-- Menon's finite theorem, in the exact local partition language. -/
theorem cosetIndexRepetition_of_solvable (G : Type)
    [Group G] [Finite G] [Group.IsSolvable G] : CosetIndexRepetition G := by
  intro n hn H g hp
  exact Erdos274.Step4.herzog_schonheim_of_solvable G (Fin n)
    (toMenonCover H g hp) (by simpa using (show 1 < n from hn))

/-- Close the manuscript's normal-extension quotient premise using the
formalized solvable-group theorem. -/
theorem normal_extension_of_solvable_quotient {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [Group.IsSolvable (G ⧸ N)] {t : ℕ} (ht : t ≠ 0)
    (hDiv : Nat.card (G ⧸ N) ∣ t)
    (hMass : kernelMass N * quotientMassBound t < 1) : CosetIndexRepetition G :=
  normal_extension N ht hDiv (cosetIndexRepetition_of_solvable (G ⧸ N)) hMass

/-- For a self-centralizing normal subgroup, the only solvability input
here is that of its actual outer automorphism group. No group
classification or estimate on the kernel's mass is packaged in this premise. -/
theorem normal_extension_of_solvable_outer {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [Group.IsSolvable (OuterAut N)]
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) {t : ℕ} (ht : t ≠ 0)
    (hDiv : Nat.card (OuterAut N) ∣ t)
    (hMass : kernelMass N * quotientMassBound t < 1) : CosetIndexRepetition G := by
  letI := quotient_solvable_of_outer N hC
  exact normal_extension_of_solvable_quotient N ht ((quotient_card_dvd_outer N hC).trans hDiv) hMass

#print axioms toMenonCover
#print axioms cosetIndexRepetition_of_solvable
#print axioms normal_extension_of_solvable_quotient
#print axioms normal_extension_of_solvable_outer
#print axioms Erdos274.Step4.herzog_schonheim_of_solvable

end HS.AlmostSimple
