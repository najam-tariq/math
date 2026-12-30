module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Witness.QuadFormClassify

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K : Type} [Field K]

/-- The six coordinates of a bivector in the ordered basis. -/
abbrev KleinSpace := (Fin 4 → K)

abbrev KleinW := ⋀[K]^2 (KleinSpace (K:=K))

abbrev KleinEA := ExteriorAlgebra K (KleinSpace (K:=K))

def kleinburgh : Module.Basis (Fin 4) K (KleinSpace (K:=K)) := Pi.basisFun K (Fin 4)

abbrev KleinSub := (Set.powersetCard (Fin 4) 2 : Type)

def kS01 : KleinSub := ⟨({0,1} : Finset (Fin 4)), by show ({0,1}:Finset (Fin 4)).card = 2; decide⟩
def kS02 : KleinSub := ⟨({0,2} : Finset (Fin 4)), by show ({0,2}:Finset (Fin 4)).card = 2; decide⟩
def kS03 : KleinSub := ⟨({0,3} : Finset (Fin 4)), by show ({0,3}:Finset (Fin 4)).card = 2; decide⟩
def kS23 : KleinSub := ⟨({2,3} : Finset (Fin 4)), by show ({2,3}:Finset (Fin 4)).card = 2; decide⟩
def kS13 : KleinSub := ⟨({1,3} : Finset (Fin 4)), by show ({1,3}:Finset (Fin 4)).card = 2; decide⟩
def kS12 : KleinSub := ⟨({1,2} : Finset (Fin 4)), by show ({1,2}:Finset (Fin 4)).card = 2; decide⟩

def kIdxFun : Fin 3 ⊕ Fin 3 → KleinSub
  | Sum.inl 0 => kS01 | Sum.inl 1 => kS02 | Sum.inl 2 => kS03
  | Sum.inr 0 => kS23 | Sum.inr 1 => kS13 | Sum.inr 2 => kS12

def kSubInvF : Finset (Fin 4) → Fin 3 ⊕ Fin 3
  | t =>
    if t = ({0,1} : Finset (Fin 4)) then Sum.inl 0
    else if t = ({0,2} : Finset (Fin 4)) then Sum.inl 1
    else if t = ({0,3} : Finset (Fin 4)) then Sum.inl 2
    else if t = ({2,3} : Finset (Fin 4)) then Sum.inr 0
    else if t = ({1,3} : Finset (Fin 4)) then Sum.inr 1
    else if t = ({1,2} : Finset (Fin 4)) then Sum.inr 2
    else Sum.inl 0

def kSubInv (s : KleinSub) : Fin 3 ⊕ Fin 3 := kSubInvF s.val

def kIdx : Fin 3 ⊕ Fin 3 ≃ KleinSub where
  toFun := kIdxFun
  invFun := kSubInv
  left_inv := by intro x; rcases x with i | i <;> fin_cases i <;> rfl
  right_inv := by
    intro s
    obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.mp s.prop
    have hmem : ({a, b} : Finset (Fin 4)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
    have hs : s = ⟨{a, b}, hmem⟩ := Subtype.ext h
    subst hs
    apply Subtype.ext
    change (kIdxFun (kSubInvF ({a, b} : Finset (Fin 4))) : KleinSub).val =
      ({a, b} : Finset (Fin 4))
    fin_cases a <;> fin_cases b <;>
      first
      | rfl
      | (exfalso; exact hab rfl)
      | decide

noncomputable def kleinFlipHalf : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K) :=
  LinearEquiv.piCongrRight fun i : Fin 3 =>
    if i = 1 then LinearEquiv.neg K else LinearEquiv.refl K K

noncomputable def kleinFlip :
    ((Fin 3 → K) × (Fin 3 → K)) ≃ₗ[K] ((Fin 3 → K) × (Fin 3 → K)) :=
  LinearEquiv.prodCongr (LinearEquiv.refl K (Fin 3 → K)) (kleinFlipHalf (K:=K))

/-- The reindexed basis of the second exterior power. -/
noncomputable def kleinBasis : Module.Basis (Fin 3 ⊕ Fin 3) K (KleinW (K:=K)) :=
  ((kleinburgh (K:=K)).exteriorPower 2).reindex kIdx.symm

/-- The coordinate equivalence from the second exterior power to two triples. -/
noncomputable def kleinPsi : KleinW (K:=K) ≃ₗ[K] ((Fin 3 → K) × (Fin 3 → K)) :=
  ((kleinBasis (K:=K)).equivFun.trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin 3) (Fin 3) K K)).trans
    (kleinFlip (K:=K))

/-- The hyperbolic form pulled back along the coordinate equivalence. -/
noncomputable def kleinDot : QuadraticForm K ((Fin 3 → K) × (Fin 3 → K)) :=
  ∑ i : Fin 3,
    QuadraticMap.linMulLin
      ((LinearMap.proj i).comp (LinearMap.fst K (Fin 3 → K) (Fin 3 → K)))
      ((LinearMap.proj i).comp (LinearMap.snd K (Fin 3 → K) (Fin 3 → K)))

theorem kleinDot_apply (a b : Fin 3 → K) :
    kleinDot (K:=K) (a,b) = dotProduct a b := by
  simp [kleinDot, QuadraticMap.sum_apply, QuadraticMap.linMulLin, dotProduct]

/-- The Plücker quadratic form on bivectors. -/
noncomputable def kleinQ : QuadraticForm K (KleinW (K:=K)) :=
  kleinDot.comp (kleinPsi (K:=K)).toLinearMap

/-- The top exterior power and its volume coordinate. -/
abbrev KleinTop (K : Type) [Field K] := ⋀[K]^4 (KleinSpace (K:=K))

def kleinTopSub : (Set.powersetCard (Fin 4) 4 : Type) :=
  ⟨Finset.univ, by show (Finset.univ : Finset (Fin 4)).card = 4; decide⟩

noncomputable def kleinTopBasis :
    Module.Basis (↑(Set.powersetCard (Fin 4) 4)) K (KleinTop (K:=K)) :=
  (kleinburgh (K:=K)).exteriorPower 4

noncomputable def kleinVol : KleinTop (K:=K) →ₗ[K] K :=
  (kleinTopBasis (K:=K)).coord kleinTopSub

def allemb (s : Fin 3 ⊕ Fin 3) : KleinSub := kIdx s

noncomputable def kleinWedge (w w' : KleinW (K:=K)) : KleinTop (K:=K) :=
  ⟨((w : KleinEA (K:=K)) * (w' : KleinEA (K:=K))),
    SetLike.mul_mem_graded w.property w'.property⟩

noncomputable def kleinB (w w' : KleinW (K:=K)) : K :=
  kleinVol (K:=K) (kleinWedge (K:=K) w w')

lemma kleinB_add_left (w w1 w2 : KleinW (K:=K)) :
    kleinB (K:=K) (w + w1) w2 = kleinB (K:=K) w w2 + kleinB (K:=K) w1 w2 := by
  unfold kleinB
  have h : kleinWedge (K:=K) (w + w1) w2 = kleinWedge (K:=K) w w2 + kleinWedge (K:=K) w1 w2 := by
    apply Subtype.ext
    simp [kleinWedge, add_mul]
  rw [h, map_add]

lemma kleinB_add_right (w w1 w2 : KleinW (K:=K)) :
    kleinB (K:=K) w (w1 + w2) = kleinB (K:=K) w w1 + kleinB (K:=K) w w2 := by
  unfold kleinB
  have h : kleinWedge (K:=K) w (w1 + w2) = kleinWedge (K:=K) w w1 + kleinWedge (K:=K) w w2 := by
    apply Subtype.ext
    simp [kleinWedge, mul_add]
  rw [h, map_add]

lemma kleinB_smul_left (a : K) (w w' : KleinW (K:=K)) :
    kleinB (K:=K) (a • w) w' = a * kleinB (K:=K) w w' := by
  unfold kleinB
  have h : kleinWedge (K:=K) (a • w) w' = a • kleinWedge (K:=K) w w' := by
    apply Subtype.ext
    exact Algebra.smul_mul_assoc a (w : KleinEA (K:=K)) (w' : KleinEA (K:=K))
  rw [h, map_smul]
  rfl

lemma kleinB_smul_right (a : K) (w w' : KleinW (K:=K)) :
    kleinB (K:=K) w (a • w') = a * kleinB (K:=K) w w' := by
  unfold kleinB
  have h : kleinWedge (K:=K) w (a • w') = a • kleinWedge (K:=K) w w' := by
    apply Subtype.ext
    exact mul_smul_comm a (w : KleinEA (K:=K)) (w' : KleinEA (K:=K))
  rw [h, map_smul]
  rfl

lemma kleinBasis_coe (s : Fin 3 ⊕ Fin 3) :
    ((kleinBasis (K:=K) s : KleinW (K:=K)) : KleinEA (K:=K)) =
      (kleinburgh (K:=K)).ExteriorAlgebra (kIdx s).val := by
  rw [kleinBasis, Module.Basis.reindex_apply]
  simp only [Equiv.symm_symm]
  rw [← ExteriorAlgebra.basis_eq_coe_basis (b:=kleinburgh (K:=K)) (m:=2) (s:=kIdx s)]

lemma kleinTopBasis_coe :
    ((kleinTopBasis (K:=K) kleinTopSub : KleinTop (K:=K)) : KleinEA (K:=K)) =
      (kleinburgh (K:=K)).ExteriorAlgebra Finset.univ := by
  change ((kleinburgh (K:=K)).exteriorPower 4 kleinTopSub : KleinEA (K:=K)) =
    (kleinburgh (K:=K)).ExteriorAlgebra Finset.univ
  rw [← ExteriorAlgebra.basis_eq_coe_basis (b:=kleinburgh (K:=K)) (m:=4) (s:=kleinTopSub)]
  rfl

lemma kleinVol_topBasis :
    kleinVol (K:=K) (kleinTopBasis (K:=K) kleinTopSub) = 1 := by
  simp [kleinVol, Module.Basis.coord_apply]

lemma kleinVol_of_coe_univ (x : KleinTop (K:=K))
    (h : (x : KleinEA (K:=K)) = (kleinburgh (K:=K)).ExteriorAlgebra Finset.univ) :
    kleinVol (K:=K) x = 1 := by
  have hx : x = kleinTopBasis (K:=K) kleinTopSub := by
    apply Subtype.ext
    rw [h, kleinTopBasis_coe]
  rw [hx, kleinVol_topBasis]

lemma kleinBasis_equivFun_single (i : Fin 3 ⊕ Fin 3) :
    (kleinBasis (K:=K)).equivFun (kleinBasis (K:=K) i) =
      Pi.single i (1:K) := by
  funext j
  rw [Module.Basis.equivFun_self, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun e => h e.symm
    simp [h, h']

lemma kleinPsi_basis_inl (i : Fin 3) :
    kleinPsi (K:=K) (kleinBasis (K:=K) (Sum.inl i)) =
      (Pi.single i (1:K), 0) := by
  have h := kleinBasis_equivFun_single (K:=K) (Sum.inl i)
  apply Prod.ext
  · funext j
    simp [kleinPsi, h, kleinFlip, LinearEquiv.sumArrowLequivProdArrow_apply_fst,
      Pi.single_apply, eq_comm]
  · funext j
    simp [kleinPsi, h, kleinFlip, kleinFlipHalf, LinearEquiv.piCongrRight_apply,
      LinearEquiv.sumArrowLequivProdArrow_apply_snd, Pi.single_apply, eq_comm]

lemma kleinPsi_basis_inr (i : Fin 3) :
    kleinPsi (K:=K) (kleinBasis (K:=K) (Sum.inr i)) =
      (0, Pi.single i (if i = 1 then (-1:K) else 1)) := by
  have h := kleinBasis_equivFun_single (K:=K) (Sum.inr i)
  apply Prod.ext
  · funext j
    simp [kleinPsi, h, kleinFlip, LinearEquiv.sumArrowLequivProdArrow_apply_fst,
      Pi.single_apply, eq_comm]
  · funext j
    simp only [kleinPsi, h, kleinFlip, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.piCongrRight_apply, kleinFlipHalf,
      LinearEquiv.sumArrowLequivProdArrow_apply_snd, Pi.single_apply]
    by_cases h1 : j = 1
    · subst h1
      simp only [↓reduceIte, LinearEquiv.neg_apply, Pi.single_apply, Sum.inr.injEq]
      by_cases hi : i = 1 <;> simp [hi, eq_comm]
    · simp only [h1, if_false, LinearEquiv.refl_apply, Pi.single_apply, Sum.inr.injEq]
      by_cases hij : i = j
      · subst hij
        simp [h1]
      · have hji : j ≠ i := fun e => hij e.symm
        simp [hji]

/-- The second exterior power of a linear equivalence. -/
noncomputable def kleinExt (L : KleinSpace (K:=K) ≃ₗ[K] KleinSpace (K:=K)) :
    KleinW (K:=K) ≃ₗ[K] KleinW (K:=K) :=
  LinearEquiv.ofLinear
    (exteriorPower.map 2 (L : KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K)))
    (exteriorPower.map 2 (L.symm : KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K)))
    (by
      apply LinearMap.ext
      intro x
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      change ((exteriorPower.map 2 (L : KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K))) ∘ₗ
        (exteriorPower.map 2 (L.symm : KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K)))) x = x
      rw [← exteriorPower.map_comp]
      have hcomp : (L : KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K)) ∘ₗ
          (L.symm : KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K)) = LinearMap.id := by
        ext v; simp
      rw [hcomp, exteriorPower.map_id]; rfl)
    (by
      apply LinearMap.ext
      intro x
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      change ((exteriorPower.map 2 (L.symm : KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K))) ∘ₗ
        (exteriorPower.map 2 (L : KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K)))) x = x
      rw [← exteriorPower.map_comp]
      have hcomp : (L.symm : KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K)) ∘ₗ
          (L : KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K)) = LinearMap.id := by
        ext v; simp
      rw [hcomp, exteriorPower.map_id]; rfl)

end
end HS.AlmostSimple.Quadratic
