import NT.RepresentationTheory.PermutationPolytopes.SmallStatement
import NT.RepresentationTheory.PermutationPolytopes.PrimeBlockAction

namespace PermutationPolytope

open scoped BigOperators

noncomputable section

variable {G V : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup V]

/-- Supported characters that generate the dual detect every nonidentity
group element, hence prove faithfulness of the permutation action. -/
theorem action_faithful_from_generation {Y : Type*} [AddAction G Y]
    (e : V ≃+ Dual G) (P : V → Prop)
    (sound : ∀ v, P v → actionSupports (e v) Y)
    (generates : ∀ (T : AddSubgroup V), (∀ v, P v → v∈T) → T=⊤)
    (g : G) (fixed : ∀ y : Y, g+ᵥy=y) : g=0 := by
  let K := ((AddChar.doubleDualEmb g).toAddMonoidHom.comp e.toAddMonoidHom).ker
  have hK : K=⊤ := by
    apply generates
    intro v hv
    obtain ⟨y,hy⟩ := sound v hv
    exact hy g (fixed y)
  apply AddChar.forall_apply_eq_zero.mp
  intro χ
  obtain ⟨v,rfl⟩ := e.surjective χ
  have hv : v∈K := by rw [hK]; exact AddSubgroup.mem_top _
  exact hv

theorem primeAllowed_generates {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ)
    (T : AddSubgroup (PrimeDual p)) (hT : ∀ v, primeAllowed p v → v∈T) : T=⊤ := by
  rw [eq_top_iff]
  intro v _
  have hAxis (i : I) (s : ZMod (p i)×ZMod (p i)) (h : axisAllowed s) :
      Pi.single i s∈T := by
    apply hT
    intro j
    by_cases he : j=i
    · subst j; simpa using h
    · simp [Pi.single_eq_of_ne he,axisAllowed]
  have hi (i : I) : Pi.single i (v i)∈T := by
    have ha := hAxis i ((v i).1,0) (Or.inr rfl)
    have hb := hAxis i (0,(v i).2) (Or.inl rfl)
    have he : Pi.single (M:=fun j => ZMod (p j)×ZMod (p j)) i ((v i).1,0) +
        Pi.single i (0,(v i).2) = Pi.single i (v i) := by
      rw [← Pi.single_add]; simp
    exact he ▸ T.add_mem ha hb
  have he : (∑ i, Pi.single i (v i))=v := by
    funext i
    simp [Finset.sum_apply]
  exact he ▸ T.sum_mem (fun i _ => hi i)

theorem primeAction_faithful {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℕ) [∀ i, NeZero (p i)] (g : PrimeDual p)
    (h : ∀ y : PrimeAction p, g+ᵥy=y) : g=0 :=
  action_faithful_from_generation (primeSelfDual p) (primeAllowed p)
    (fun v => (primeAction_support p v).mpr) (primeAllowed_generates p) g h

private theorem binary_single_allowed (i : Fin 4) (z : ZMod 2) :
    binaryAllowed (Pi.single i z) := by
  have h : ∀ (i : Fin 4) (z : ZMod 2), binaryAllowed (Pi.single i z) := by decide +kernel
  exact h i z

private theorem ternary_single_allowed (i : Fin 2) (z : ZMod 3) :
    ternaryAllowed (Pi.single i z) := by
  have h : ∀ (i : Fin 2) (z : ZMod 3), ternaryAllowed (Pi.single i z) := by decide +kernel
  exact h i z

theorem smallAllowed_generates (T : AddSubgroup SmallDual)
    (hT : ∀ v, smallAllowed v → v∈T) : T=⊤ := by
  rw [eq_top_iff]
  intro v _
  have hB (i : Fin 4) : (Pi.single i (v.1 i),0)∈T :=
    hT _ ⟨binary_single_allowed i _,Or.inl rfl⟩
  have hC (i : Fin 2) : (0,Pi.single i (v.2 i))∈T :=
    hT _ ⟨Or.inl rfl,ternary_single_allowed i _⟩
  have eqB : (∑ i : Fin 4, (Pi.single i (v.1 i),0) : SmallDual)=(v.1,0) := by
    apply Prod.ext
    · funext j
      exact (congrFun (map_sum (AddMonoidHom.fst Binary Ternary)
        (fun i => (Pi.single i (v.1 i),0)) Finset.univ) j).trans (by simp [Finset.sum_apply])
    · rw [show (∑ i : Fin 4, (Pi.single i (v.1 i),0) : SmallDual).2 =
          ∑ _ : Fin 4, (0:Ternary) from
        map_sum (AddMonoidHom.snd Binary Ternary)
          (fun i : Fin 4 => (Pi.single i (v.1 i),0)) Finset.univ]
      simp
  have eqC : (∑ i : Fin 2, (0,Pi.single i (v.2 i)) : SmallDual)=(0,v.2) := by
    apply Prod.ext
    · rw [show (∑ i : Fin 2, (0,Pi.single i (v.2 i)) : SmallDual).1 =
          ∑ _ : Fin 2, (0:Binary) from
        map_sum (AddMonoidHom.fst Binary Ternary)
          (fun i : Fin 2 => (0,Pi.single i (v.2 i))) Finset.univ]
      simp
    · funext j
      exact (congrFun (map_sum (AddMonoidHom.snd Binary Ternary)
        (fun i => (0,Pi.single i (v.2 i))) Finset.univ) j).trans (by simp [Finset.sum_apply])
  have he : (v.1,0)+(0,v.2)=v := by ext <;> simp
  exact he ▸ T.add_mem (eqB ▸ T.sum_mem (fun i _ => hB i)) (eqC ▸ T.sum_mem (fun i _ => hC i))

theorem smallAction_faithful (g : SmallDual) (h : ∀ y : SmallAction, g+ᵥy=y) : g=0 :=
  action_faithful_from_generation smallSelfDual smallAllowed
    (fun v => (smallAction_support v).mpr) smallAllowed_generates g h

#print axioms primeAction_faithful
#print axioms smallAction_faithful

end
end PermutationPolytope
