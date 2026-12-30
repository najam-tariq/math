module

public import Witness.QuadKlein
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Data.Finset.Sort

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.whnf.reducibleClassField false
set_option backward.defeqAttrib.useBackward true
set_option backward.dsimp.useDefEqAttr false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Matrix
open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K : Type} [Field K]

/-! Coordinates in the six-element basis of the second exterior power. -/

lemma kleinPsi_apply (w : KleinW (K:=K)) :
    kleinPsi (K:=K) w =
      (fun i : Fin 3 => (kleinBasis (K:=K)).coord (Sum.inl i) w,
       fun j : Fin 3 => (if j = 1 then (-1 : K) else 1) *
         (kleinBasis (K:=K)).coord (Sum.inr j) w) := by
  apply Prod.ext
  · funext i
    simp [kleinPsi, kleinFlip, LinearEquiv.sumArrowLequivProdArrow_apply_fst,
      Module.Basis.coord_apply]
  · funext j
    by_cases h : j = 1
    · subst h
      simp [kleinPsi, kleinFlip, kleinFlipHalf, LinearEquiv.piCongrRight_apply,
        LinearEquiv.sumArrowLequivProdArrow_apply_snd, Module.Basis.coord_apply]
    · simp [kleinPsi, kleinFlip, kleinFlipHalf, LinearEquiv.piCongrRight_apply,
        LinearEquiv.sumArrowLequivProdArrow_apply_snd, Module.Basis.coord_apply, h]

lemma kleinQ_apply (w : KleinW (K:=K)) :
    kleinQ (K:=K) w =
      (kleinBasis (K:=K)).coord (Sum.inl 0) w * (kleinBasis (K:=K)).coord (Sum.inr 0) w -
      (kleinBasis (K:=K)).coord (Sum.inl 1) w * (kleinBasis (K:=K)).coord (Sum.inr 1) w +
      (kleinBasis (K:=K)).coord (Sum.inl 2) w * (kleinBasis (K:=K)).coord (Sum.inr 2) w := by
  have h := kleinPsi_apply (K:=K) w
  calc kleinQ (K:=K) w = kleinDot (K:=K) (kleinPsi (K:=K) w) := rfl
    _ = dotProduct (kleinPsi (K:=K) w).1 (kleinPsi (K:=K) w).2 := kleinDot_apply _ _
    _ = _ := by
      rw [h]
      simp [dotProduct, Fin.sum_univ_three]
      ring

lemma kleinBasis_coord_basis (s t : Fin 3 ⊕ Fin 3) :
    (kleinBasis (K:=K)).coord s (kleinBasis (K:=K) t) =
      if s = t then (1 : K) else 0 := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_self]
  by_cases h : s = t
  · subst h; simp
  · simp [h]

lemma kleinQ_basis (t : Fin 3 ⊕ Fin 3) : kleinQ (K:=K) (kleinBasis t) = 0 := by
  rw [kleinQ_apply]
  simp only [kleinBasis_coord_basis]
  rcases t with i | i <;> fin_cases i <;> simp

/-! Explicit enumeration of the six coordinate pairs. -/

def kPair : Fin 3 ⊕ Fin 3 → Fin 2 → Fin 4
  | Sum.inl 0 => ![0,1] | Sum.inl 1 => ![0,2] | Sum.inl 2 => ![0,3]
  | Sum.inr 0 => ![2,3] | Sum.inr 1 => ![1,3] | Sum.inr 2 => ![1,2]

lemma ofFin_apply_zero (t : Fin 3 ⊕ Fin 3) :
    (Set.powersetCard.ofFinEmbEquiv.symm (kIdx t) : Fin 2 → Fin 4) 0 = kPair t 0 := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  have h0 : (0 : Fin 2) = ⟨0, by decide⟩ := rfl
  erw [h0, Finset.orderEmbOfFin_zero]
  rcases t with i | i
  · fin_cases i <;> simp [kIdx, kIdxFun, kPair, kS01, kS02, kS03]
  · fin_cases i <;> simp [kIdx, kIdxFun, kPair, kS23, kS13, kS12]

lemma ofFin_apply_one (t : Fin 3 ⊕ Fin 3) :
    (Set.powersetCard.ofFinEmbEquiv.symm (kIdx t) : Fin 2 → Fin 4) 1 = kPair t 1 := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  have h := Finset.orderEmbOfFin_last (s := (kIdx t).val) (h := (kIdx t).prop) (by decide)
  have e : (1 : Fin 2) = ⟨2 - 1, Nat.sub_lt (by decide) (Nat.succ_pos 0)⟩ := by
    apply Fin.ext; rfl
  rw [e, h]
  rcases t with i | i
  · fin_cases i <;> simp [kIdx, kIdxFun, kPair, kS01, kS02, kS03]
  · fin_cases i <;> simp [kIdx, kIdxFun, kPair, kS23, kS13, kS12]

lemma ofFin_kIdx (t : Fin 3 ⊕ Fin 3) :
    (Set.powersetCard.ofFinEmbEquiv.symm (kIdx t) : Fin 2 → Fin 4) = kPair t := by
  funext l
  fin_cases l
  · exact ofFin_apply_zero t
  · exact ofFin_apply_one t

lemma kleinBasis_eq_family (t : Fin 3 ⊕ Fin 3) :
    kleinBasis (K:=K) t =
      exteriorPower.ιMulti_family K 2 (kleinburgh (K:=K)) (kIdx t) := by
  apply Subtype.ext
  rw [kleinBasis_coe, exteriorPower.ιMulti_family_apply_coe]
  exact ExteriorAlgebra.basis_apply_powersetCard (b:=kleinburgh (K:=K)) (m:=2) (s:=kIdx t)

lemma kleinBasis_pair (t : Fin 3 ⊕ Fin 3) :
    kleinBasis (K:=K) t =
      exteriorPower.ιMulti K 2 (fun i : Fin 2 => kleinburgh (K:=K) (kPair t i)) := by
  rw [kleinBasis_eq_family, exteriorPower.ιMulti_family]
  congr 1
  funext i
  rw [← ofFin_kIdx t]
  rfl

/-! Alternating bilinearity of iotaMulti in two variables. -/

lemma iota2_add_left (x z y : Fin 4 → K) :
    exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![x + z, y] i) =
      exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![x, y] i) +
      exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![z, y] i) := by
  let v : Fin 2 → (Fin 4 → K) := ![0, y]
  have h1 : (fun i : Fin 2 => ![x + z, y] i) = Function.update v 0 (x + z) := by
    funext i; fin_cases i <;> rfl
  have h2 : (fun i : Fin 2 => ![x, y] i) = Function.update v 0 x := by
    funext i; fin_cases i <;> rfl
  have h3 : (fun i : Fin 2 => ![z, y] i) = Function.update v 0 z := by
    funext i; fin_cases i <;> rfl
  rw [h1, h2, h3, AlternatingMap.map_update_add]

lemma iota2_smul_left (r : K) (x y : Fin 4 → K) :
    exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![r • x, y] i) =
      r • exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![x, y] i) := by
  let v : Fin 2 → (Fin 4 → K) := ![0, y]
  have h1 : (fun i : Fin 2 => ![r • x, y] i) = Function.update v 0 (r • x) := by
    funext i; fin_cases i <;> rfl
  have h2 : (fun i : Fin 2 => ![x, y] i) = Function.update v 0 x := by
    funext i; fin_cases i <;> rfl
  rw [h1, h2, AlternatingMap.map_update_smul]

lemma iota2_add_right (x y z : Fin 4 → K) :
    exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![x, y + z] i) =
      exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![x, y] i) +
      exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![x, z] i) := by
  let v : Fin 2 → (Fin 4 → K) := ![x, 0]
  have h1 : (fun i : Fin 2 => ![x, y + z] i) = Function.update v 1 (y + z) := by
    funext i; fin_cases i <;> rfl
  have h2 : (fun i : Fin 2 => ![x, y] i) = Function.update v 1 y := by
    funext i; fin_cases i <;> rfl
  have h3 : (fun i : Fin 2 => ![x, z] i) = Function.update v 1 z := by
    funext i; fin_cases i <;> rfl
  rw [h1, h2, h3, AlternatingMap.map_update_add]

lemma iota2_smul_right (r : K) (x y : Fin 4 → K) :
    exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![x, r • y] i) =
      r • exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![x, y] i) := by
  let v : Fin 2 → (Fin 4 → K) := ![x, 0]
  have h1 : (fun i : Fin 2 => ![x, r • y] i) = Function.update v 1 (r • y) := by
    funext i; fin_cases i <;> rfl
  have h2 : (fun i : Fin 2 => ![x, y] i) = Function.update v 1 y := by
    funext i; fin_cases i <;> rfl
  rw [h1, h2, AlternatingMap.map_update_smul]

lemma iota2_self (x : Fin 4 → K) :
    exteriorPower.ιMulti K 2 (fun i : Fin 2 => ![x, x] i) = 0 := by
  apply AlternatingMap.map_eq_zero_of_eq (i := (0 : Fin 2)) (j := (1 : Fin 2))
  · rfl
  · decide

lemma iota2_fun_eq (v : Fin 2 → (Fin 4 → K)) (x y : Fin 4 → K)
    (h0 : v 0 = x) (h1 : v 1 = y) :
    exteriorPower.ιMulti K 2 v = exteriorPower.ιMulti K 2 ![x, y] := by
  congr 1
  funext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-! The linear action on bivectors. -/

def kleinLin (M : Matrix (Fin 4) (Fin 4) K) :
    KleinW (K:=K) →ₗ[K] KleinW (K:=K) :=
  exteriorPower.map 2 (Matrix.toLin' M)

lemma toLin_diag_apply (D : Fin 4 → K) (i : Fin 4) :
    Matrix.toLin' (Matrix.diagonal D) (kleinburgh (K:=K) i) =
      D i • kleinburgh (K:=K) i := by
  funext r
  rw [Matrix.toLin'_apply, kleinburgh, Pi.basisFun_apply]
  simp only [Matrix.diagonal_mulVec_single, Pi.single_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  by_cases h : r = i <;> simp [h]

lemma kleinLin_diag_basis (D : Fin 4 → K) (t : Fin 3 ⊕ Fin 3) :
    kleinLin (Matrix.diagonal D) (kleinBasis (K:=K) t) =
      (D (kPair t 0) * D (kPair t 1)) • kleinBasis (K:=K) t := by
  have hfun : (fun i : Fin 2 => Matrix.toLin' (Matrix.diagonal D) (kleinburgh (K:=K) (kPair t i))) =
      fun i => D (kPair t i) • kleinburgh (K:=K) (kPair t i) := by
    funext i; rw [toLin_diag_apply]
  unfold kleinLin
  rw [kleinBasis_pair, exteriorPower.map_apply_ιMulti]
  change exteriorPower.ιMulti K 2 (fun i : Fin 2 => Matrix.toLin' (Matrix.diagonal D) (kleinburgh (K:=K) (kPair t i))) = _
  rw [hfun]
  have h1 : exteriorPower.ιMulti K 2 (fun i : Fin 2 => D (kPair t i) • kleinburgh (K:=K) (kPair t i))
      = exteriorPower.ιMulti K 2 ![D (kPair t 0) • kleinburgh (K:=K) (kPair t 0),
          D (kPair t 1) • kleinburgh (K:=K) (kPair t 1)] := by
    apply iota2_fun_eq <;> rfl
  rw [h1, iota2_smul_left, iota2_smul_right, smul_smul]
  have hpair : (fun i : Fin 2 => ![kleinburgh (K:=K) (kPair t 0), kleinburgh (K:=K) (kPair t 1)] i)
      = fun i => kleinburgh (K:=K) (kPair t i) := by
    funext i; fin_cases i <;> rfl
  rw [hpair, ← kleinBasis_pair]

/-! The top-wedge coefficient form on bivectors. -/

lemma kleinVol_of_coe_smul_univ (x : KleinTop (K:=K)) (c : K)
    (h : (x : KleinEA (K:=K)) = c • (kleinburgh (K:=K)).ExteriorAlgebra Finset.univ) :
    kleinVol (K:=K) x = c := by
  have hx : x = c • kleinTopBasis (K:=K) kleinTopSub := by
    apply Subtype.ext
    rw [h]
    change c • (kleinburgh (K:=K)).ExteriorAlgebra Finset.univ = c • (kleinTopBasis (K:=K) kleinTopSub : KleinEA (K:=K))
    rw [kleinTopBasis_coe]
  rw [hx, map_smul, kleinVol_topBasis, smul_eq_mul, mul_one]

lemma kleinB_basis_zero_of_not_disjoint (s t : Fin 3 ⊕ Fin 3)
    (h : ¬ Disjoint (kIdx s).val (kIdx t).val) :
    kleinB (K:=K) (kleinBasis s) (kleinBasis t) = 0 := by
  apply kleinVol_of_coe_smul_univ (c := 0)
  show ((kleinWedge (K:=K) (kleinBasis s) (kleinBasis t) : KleinTop (K:=K)) : KleinEA (K:=K)) = _
  simp only [kleinWedge, zero_smul]
  rw [kleinBasis_coe, kleinBasis_coe]
  exact ExteriorAlgebra.basis_mul_of_not_disjoint (b := kleinburgh (K:=K)) (s := kIdx s) (t := kIdx t) h

lemma kleinB_basis_of_disjoint (s t : Fin 3 ⊕ Fin 3)
    (h : Disjoint (kIdx s).val (kIdx t).val) :
    kleinB (K:=K) (kleinBasis s) (kleinBasis t) =
      (((Equiv.Perm.sign (Set.powersetCard.permOfDisjoint h) : ℤˣ) : ℤ) : K) := by
  apply kleinVol_of_coe_smul_univ
  show ((kleinWedge (K:=K) (kleinBasis s) (kleinBasis t) : KleinTop (K:=K)) : KleinEA (K:=K)) = _
  simp only [kleinWedge]
  rw [kleinBasis_coe, kleinBasis_coe]
  have hm := ExteriorAlgebra.basis_mul_of_disjoint (b := kleinburgh (K:=K)) (s := kIdx s) (t := kIdx t) h
  rw [hm]
  have hdup : Set.powersetCard.disjUnion h = kleinTopSub := by
    apply Subtype.ext
    show ((kIdx s).val.disjUnion (kIdx t).val h) = (kleinTopSub).val
    rw [Finset.disjUnion_eq_union]
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint h]
    rw [(kIdx s).prop, (kIdx t).prop]
    simp
  rw [hdup, Units.smul_def]
  rw [Int.cast_smul_eq_zsmul]
  simp [kleinTopSub]

lemma ofFin_top : (Set.powersetCard.ofFinEmbEquiv.symm (kleinTopSub) : Fin 4 → Fin 4) = id := by
  funext i
  erw [Set.powersetCard.ofFinEmbEquiv_symm_apply, Finset.orderEmbOfFin_apply]
  simp [kleinTopSub, Fin.sort_univ]

lemma kleinVol_ιMulti_four_top :
    kleinVol (K:=K) (exteriorPower.ιMulti K 4 (kleinburgh (K:=K))) = 1 := by
  have h : exteriorPower.ιMulti_family K 4 (kleinburgh (K:=K)) kleinTopSub =
      exteriorPower.ιMulti K 4 (kleinburgh (K:=K)) := by
    rw [exteriorPower.ιMulti_family]
    congr 1
    rw [ofFin_top]; rfl
  rw [← kleinVol_topBasis]
  congr 1
  apply Subtype.ext
  show ((exteriorPower.ιMulti K 4 (kleinburgh (K:=K)) : KleinTop (K:=K)) : KleinEA (K:=K)) =
    ((kleinTopBasis (K:=K) kleinTopSub : KleinTop (K:=K)) : KleinEA (K:=K))
  rw [kleinTopBasis_coe, exteriorPower.ιMulti_apply_coe]
  change ExteriorAlgebra.ιMulti K 4 (kleinburgh (K:=K)) =
    (kleinburgh (K:=K)).ExteriorAlgebra ↑kleinTopSub
  rw [ExteriorAlgebra.basis_apply_powersetCard]
  rw [← exteriorPower.ιMulti_apply_coe, ← exteriorPower.ιMulti_family_apply_coe]
  exact congrArg (fun x : KleinTop (K:=K) => (x : KleinEA (K:=K))) h.symm

lemma kleinVol_ιMulti_perm (σ : Equiv.Perm (Fin 4)) :
    kleinVol (K:=K) (exteriorPower.ιMulti K 4 (fun i => kleinburgh (K:=K) (σ i))) =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) := by
  have h := AlternatingMap.map_perm (exteriorPower.ιMulti K 4 (M := Fin 4 → K))
    (fun i => kleinburgh (K:=K) i) σ
  change exteriorPower.ιMulti K 4 (kleinburgh (K:=K) ∘ σ) =
    (Equiv.Perm.sign σ) • exteriorPower.ιMulti K 4 (kleinburgh (K:=K)) at h
  have h' : exteriorPower.ιMulti K 4 (fun i => kleinburgh (K:=K) (σ i)) =
      (Equiv.Perm.sign σ) • exteriorPower.ιMulti K 4 (kleinburgh (K:=K)) := h
  rw [h', Units.smul_def, map_zsmul, kleinVol_ιMulti_four_top]
  rw [zsmul_eq_mul, mul_one]

lemma kleinB_basis_00 :
    kleinB (K:=K) (kleinBasis (Sum.inl 0)) (kleinBasis (Sum.inr 0)) = 1 := by
  have htop : kleinWedge (K:=K) (kleinBasis (Sum.inl 0)) (kleinBasis (Sum.inr 0)) =
      exteriorPower.ιMulti K 4 (fun i => kleinburgh (K:=K) i) := by
    apply Subtype.ext
    show (kleinBasis (K:=K) (Sum.inl 0) : KleinEA (K:=K)) * (kleinBasis (K:=K) (Sum.inr 0) : KleinEA (K:=K)) = _
    rw [kleinBasis_pair, kleinBasis_pair]
    rw [exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe]
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
    congr 1
    funext i; fin_cases i <;> rfl
  unfold kleinB
  rw [htop]
  simpa using (kleinVol_ιMulti_perm (K:=K) (1 : Equiv.Perm (Fin 4)))

lemma kleinB_basis_11 :
    kleinB (K:=K) (kleinBasis (Sum.inl 1)) (kleinBasis (Sum.inr 1)) = -1 := by
  have htop : kleinWedge (K:=K) (kleinBasis (Sum.inl 1)) (kleinBasis (Sum.inr 1)) =
      exteriorPower.ιMulti K 4 (fun i => kleinburgh (K:=K) ((Equiv.swap (1:Fin 4) 2) i)) := by
    apply Subtype.ext
    show (kleinBasis (K:=K) (Sum.inl 1) : KleinEA (K:=K)) * (kleinBasis (K:=K) (Sum.inr 1) : KleinEA (K:=K)) = _
    rw [kleinBasis_pair, kleinBasis_pair]
    rw [exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe]
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
    congr 1
    funext i; fin_cases i <;> first | rfl | (congr 1; decide)
  unfold kleinB
  rw [htop, kleinVol_ιMulti_perm (Equiv.swap (1:Fin 4) 2)]
  have hs : Equiv.Perm.sign (Equiv.swap (1:Fin 4) 2) = (-1 : ℤˣ) := by
    simp
  rw [hs]; simp

lemma kleinB_basis_22 :
    kleinB (K:=K) (kleinBasis (Sum.inl 2)) (kleinBasis (Sum.inr 2)) = 1 := by
  have htop : kleinWedge (K:=K) (kleinBasis (Sum.inl 2)) (kleinBasis (Sum.inr 2)) =
      exteriorPower.ιMulti K 4 (fun i => kleinburgh (K:=K)
        ((Equiv.swap (1:Fin 4) 2 * Equiv.swap (1:Fin 4) 3) i)) := by
    apply Subtype.ext
    show (kleinBasis (K:=K) (Sum.inl 2) : KleinEA (K:=K)) * (kleinBasis (K:=K) (Sum.inr 2) : KleinEA (K:=K)) = _
    rw [kleinBasis_pair, kleinBasis_pair]
    rw [exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe]
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
    congr 1
    funext i; fin_cases i <;> first | rfl | (congr 1; decide)
  unfold kleinB
  rw [htop, kleinVol_ιMulti_perm (Equiv.swap (1:Fin 4) 2 * Equiv.swap (1:Fin 4) 3)]
  have hs : Equiv.Perm.sign (Equiv.swap (1:Fin 4) 2 * Equiv.swap (1:Fin 4) 3) = 1 := by
    rw [Equiv.Perm.sign_mul]; simp
  rw [hs]; simp

lemma kleinB_basis_r00 :
    kleinB (K:=K) (kleinBasis (Sum.inr 0)) (kleinBasis (Sum.inl 0)) = 1 := by
  have htop : kleinWedge (K:=K) (kleinBasis (Sum.inr 0)) (kleinBasis (Sum.inl 0)) =
      exteriorPower.ιMulti K 4 (fun i => kleinburgh (K:=K)
        ((Equiv.swap (0:Fin 4) 2 * Equiv.swap (1:Fin 4) 3) i)) := by
    apply Subtype.ext
    show (kleinBasis (K:=K) (Sum.inr 0) : KleinEA (K:=K)) * (kleinBasis (K:=K) (Sum.inl 0) : KleinEA (K:=K)) = _
    rw [kleinBasis_pair, kleinBasis_pair]
    rw [exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe]
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
    congr 1
    funext i; fin_cases i <;> first | rfl | (congr 1; decide)
  unfold kleinB
  rw [htop, kleinVol_ιMulti_perm (Equiv.swap (0:Fin 4) 2 * Equiv.swap (1:Fin 4) 3)]
  have hs : Equiv.Perm.sign (Equiv.swap (0:Fin 4) 2 * Equiv.swap (1:Fin 4) 3) = 1 := by
    rw [Equiv.Perm.sign_mul]; simp
  rw [hs]; simp

lemma kleinB_basis_r11 :
    kleinB (K:=K) (kleinBasis (Sum.inr 1)) (kleinBasis (Sum.inl 1)) = -1 := by
  have htop : kleinWedge (K:=K) (kleinBasis (Sum.inr 1)) (kleinBasis (Sum.inl 1)) =
      exteriorPower.ιMulti K 4 (fun i => kleinburgh (K:=K)
        ((Equiv.swap (0:Fin 4) 2 * Equiv.swap (0:Fin 4) 3 * Equiv.swap (0:Fin 4) 1) i)) := by
    apply Subtype.ext
    show (kleinBasis (K:=K) (Sum.inr 1) : KleinEA (K:=K)) * (kleinBasis (K:=K) (Sum.inl 1) : KleinEA (K:=K)) = _
    rw [kleinBasis_pair, kleinBasis_pair]
    rw [exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe]
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
    congr 1
    funext i; fin_cases i <;> first | rfl | (congr 1; decide)
  unfold kleinB
  rw [htop, kleinVol_ιMulti_perm (Equiv.swap (0:Fin 4) 2 * Equiv.swap (0:Fin 4) 3 * Equiv.swap (0:Fin 4) 1)]
  have hs : Equiv.Perm.sign (Equiv.swap (0:Fin 4) 2 * Equiv.swap (0:Fin 4) 3 * Equiv.swap (0:Fin 4) 1) = (-1 : ℤˣ) := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul]; simp
  rw [hs]; simp

lemma kleinB_basis_r22 :
    kleinB (K:=K) (kleinBasis (Sum.inr 2)) (kleinBasis (Sum.inl 2)) = 1 := by
  have htop : kleinWedge (K:=K) (kleinBasis (Sum.inr 2)) (kleinBasis (Sum.inl 2)) =
      exteriorPower.ιMulti K 4 (fun i => kleinburgh (K:=K)
        ((Equiv.swap (0:Fin 4) 2 * Equiv.swap (0:Fin 4) 1) i)) := by
    apply Subtype.ext
    show (kleinBasis (K:=K) (Sum.inr 2) : KleinEA (K:=K)) * (kleinBasis (K:=K) (Sum.inl 2) : KleinEA (K:=K)) = _
    rw [kleinBasis_pair, kleinBasis_pair]
    rw [exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe]
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
    congr 1
    funext i; fin_cases i <;> first | rfl | (congr 1; decide)
  unfold kleinB
  rw [htop, kleinVol_ιMulti_perm (Equiv.swap (0:Fin 4) 2 * Equiv.swap (0:Fin 4) 1)]
  have hs : Equiv.Perm.sign (Equiv.swap (0:Fin 4) 2 * Equiv.swap (0:Fin 4) 1) = 1 := by
    rw [Equiv.Perm.sign_mul]; simp
  rw [hs]; simp

def kleinJ (s t : Fin 3 ⊕ Fin 3) : K :=
  match s, t with
  | Sum.inl 0, Sum.inr 0 => 1
  | Sum.inl 1, Sum.inr 1 => -1
  | Sum.inl 2, Sum.inr 2 => 1
  | Sum.inr 0, Sum.inl 0 => 1
  | Sum.inr 1, Sum.inl 1 => -1
  | Sum.inr 2, Sum.inl 2 => 1
  | _, _ => 0

lemma kleinB_basis_apply (s t : Fin 3 ⊕ Fin 3) :
    kleinB (K:=K) (kleinBasis s) (kleinBasis t) = kleinJ (K:=K) s t := by
  rcases s with i | i <;> fin_cases i <;> rcases t with j | j <;> fin_cases j
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · exact kleinB_basis_00
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · exact kleinB_basis_11
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · exact kleinB_basis_22
  · exact kleinB_basis_r00
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · exact kleinB_basis_r11
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · exact kleinB_basis_r22
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl
  · rw [kleinB_basis_zero_of_not_disjoint _ _ (by decide)]; rfl

lemma polar_kleinQ_apply (w w' : KleinW (K:=K)) :
    QuadraticMap.polar (kleinQ (K:=K)) w w' =
      dotProduct (kleinPsi (K:=K) w).1 (kleinPsi (K:=K) w').2 +
      dotProduct (kleinPsi (K:=K) w').1 (kleinPsi (K:=K) w).2 := by
  have h : (kleinPsi (K:=K)).toLinearMap (w + w') = kleinPsi w + kleinPsi w' :=
    map_add (kleinPsi (K:=K)).toLinearMap w w'
  simp only [QuadraticMap.polar, kleinQ, QuadraticMap.comp_apply]
  rw [h]
  rw [kleinDot_apply]
  simp only [Prod.fst_add, Prod.snd_add]
  rw [kleinDot_apply, kleinDot_apply]
  simp [dotProduct, Fin.sum_univ_three]
  ring

lemma polar_kleinQ_basis (s t : Fin 3 ⊕ Fin 3) :
    QuadraticMap.polar (kleinQ (K:=K)) (kleinBasis s) (kleinBasis t) =
      kleinB (K:=K) (kleinBasis s) (kleinBasis t) := by
  rw [polar_kleinQ_apply, kleinB_basis_apply]
  rcases s with i | i <;> fin_cases i <;> rcases t with j | j <;> fin_cases j <;>
    simp [kleinPsi_basis_inl, kleinPsi_basis_inr, kleinJ, dotProduct, Pi.single_apply]


/-! Bilinear structure of kleinB and naturality of exterior algebra maps. -/

lemma kleinB_zero_left (w : KleinW (K:=K)) : kleinB (K:=K) 0 w = 0 := by
  apply kleinVol_of_coe_smul_univ (c := 0)
  show (((0 : KleinW (K:=K)) : KleinEA (K:=K)) * (w : KleinEA (K:=K))) = _
  simp

lemma kleinB_zero_right (w : KleinW (K:=K)) : kleinB (K:=K) w 0 = 0 := by
  apply kleinVol_of_coe_smul_univ (c := 0)
  show ((w : KleinEA (K:=K)) * ((0 : KleinW (K:=K)) : KleinEA (K:=K))) = _
  simp

lemma kleinB_sum_left {ι : Type*} (s : Finset ι) (f : ι → KleinW (K:=K)) (w : KleinW (K:=K)) :
    kleinB (K:=K) (∑ i ∈ s, f i) w = ∑ i ∈ s, kleinB (K:=K) (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kleinB_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, kleinB_add_left, ih, Finset.sum_insert ha]

lemma kleinB_sum_right {ι : Type*} (s : Finset ι) (w : KleinW (K:=K)) (f : ι → KleinW (K:=K)) :
    kleinB (K:=K) w (∑ i ∈ s, f i) = ∑ i ∈ s, kleinB (K:=K) w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kleinB_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, kleinB_add_right, ih, Finset.sum_insert ha]

def kleinBlin : KleinW (K:=K) →ₗ[K] KleinW (K:=K) →ₗ[K] K where
  toFun w :=
    { toFun := fun w' => kleinB (K:=K) w w'
      map_add' := fun w1 w2 => kleinB_add_right w w1 w2
      map_smul' := fun a w' => by simp [kleinB_smul_right] }
  map_add' := fun w1 w2 => by
    apply LinearMap.ext; intro w'
    simp [kleinB_add_left]
  map_smul' := fun a w => by
    apply LinearMap.ext; intro w'
    simp [kleinB_smul_left]

lemma polar_kleinQ_eq_kleinB (w w' : KleinW (K:=K)) :
    QuadraticMap.polar (kleinQ (K:=K)) w w' = kleinB (K:=K) w w' := by
  have h : QuadraticMap.polarBilin (kleinQ (K:=K)) = kleinBlin (K:=K) := by
    apply LinearMap.ext_basis (b₁ := kleinBasis (K:=K)) (b₂ := kleinBasis (K:=K))
    intro s t
    rw [QuadraticMap.polarBilin_apply_apply, polar_kleinQ_basis]
    rfl
  have := LinearMap.congr_fun (LinearMap.congr_fun h w) w'
  exact this

lemma ea_map_eq (n : ℕ) (f : KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K))
    (x : ⋀[K]^n (KleinSpace (K:=K))) :
    ExteriorAlgebra.map f (x : KleinEA (K:=K)) =
      ((exteriorPower.map n f x : ⋀[K]^n (KleinSpace (K:=K))) : KleinEA (K:=K)) := by
  let L1 : (⋀[K]^n (KleinSpace (K:=K))) →ₗ[K] KleinEA (K:=K) :=
    (ExteriorAlgebra.map f).toLinearMap.comp (Submodule.subtype (⋀[K]^n (KleinSpace (K:=K))))
  let L2 : (⋀[K]^n (KleinSpace (K:=K))) →ₗ[K] KleinEA (K:=K) :=
    (Submodule.subtype (⋀[K]^n (KleinSpace (K:=K)))).comp (exteriorPower.map n f)
  change L1 x = L2 x
  suffices h : L1 = L2 by rw [h]
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro a
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, L1, L2,
    AlgHom.toLinearMap_apply, Submodule.coe_subtype, exteriorPower.map_apply_ιMulti,
    exteriorPower.ιMulti_apply_coe]
  exact ExteriorAlgebra.map_apply_ιMulti f a

lemma kleinTopSub_unique (u : Set.powersetCard (Fin 4) 4) : u = kleinTopSub := by
  apply Subtype.ext
  apply Finset.eq_univ_of_card
  rw [u.prop]
  simp

lemma kleinTop_eq_smul (x : KleinTop (K:=K)) :
    x = kleinVol (K:=K) x • kleinTopBasis (K:=K) kleinTopSub := by
  conv_lhs => rw [← Module.Basis.sum_repr (kleinTopBasis (K:=K)) x]
  rw [Finset.sum_eq_single kleinTopSub]
  · rw [kleinVol, Module.Basis.coord_apply]
  · intro b _ hb
    have hb' : b = kleinTopSub := kleinTopSub_unique b
    exact absurd hb' hb
  · intro h; exact absurd (Finset.mem_univ _) h

lemma kleinVol_ιMulti_apply (v : Fin 4 → KleinSpace (K:=K)) :
    kleinVol (K:=K) (exteriorPower.ιMulti K 4 v) =
      (Matrix.of (fun i j : Fin 4 => v i j)).det := by
  change ((kleinburgh (K:=K)).exteriorPower 4).coord kleinTopSub
      (exteriorPower.ιMulti K 4 v) = _
  rw [exteriorPower.basis_coord (R := K) (n := 4) (b := kleinburgh (K:=K)) (kleinTopSub)]
  rw [exteriorPower.ιMultiDual_apply_ιMulti]
  congr 1
  ext i j
  rw [Matrix.of_apply, ofFin_top]
  simp [kleinburgh]

lemma kleinVol_ιMulti_toLin' (M : Matrix (Fin 4) (Fin 4) K) :
    kleinVol (K:=K) (exteriorPower.ιMulti K 4
      (fun i => (Matrix.toLin' M) (kleinburgh (K:=K) i))) = Matrix.det M := by
  rw [kleinVol_ιMulti_apply]
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp [kleinburgh, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]

lemma kleinVol_map_four_top (M : Matrix (Fin 4) (Fin 4) K) :
    kleinVol (K:=K) (exteriorPower.map 4 (Matrix.toLin' M) (kleinTopBasis (K:=K) kleinTopSub)) =
      Matrix.det M := by
  have htop : kleinTopBasis (K:=K) kleinTopSub =
      exteriorPower.ιMulti K 4 (kleinburgh (K:=K)) := by
    rw [kleinTopBasis, exteriorPower.basis_apply]
    rw [exteriorPower.ιMulti_family]
    congr 1
    rw [ofFin_top]; rfl
  rw [htop, exteriorPower.map_apply_ιMulti]
  exact kleinVol_ιMulti_toLin' M

lemma kleinVol_map_four_toLin' (M : Matrix (Fin 4) (Fin 4) K) (x : KleinTop (K:=K)) :
    kleinVol (K:=K) (exteriorPower.map 4 (Matrix.toLin' M) x) =
      Matrix.det M * kleinVol (K:=K) x := by
  rw [kleinTop_eq_smul (K:=K) x]
  rw [map_smul (exteriorPower.map 4 (Matrix.toLin' M))]
  rw [map_smul (kleinVol (K:=K)), map_smul (kleinVol (K:=K))]
  rw [kleinVol_map_four_top M, kleinVol_topBasis]
  simp [mul_comm]

lemma kleinWedge_map (M : Matrix (Fin 4) (Fin 4) K) (w w' : KleinW (K:=K)) :
    kleinWedge (K:=K) (kleinLin M w) (kleinLin M w') =
      exteriorPower.map 4 (Matrix.toLin' M) (kleinWedge (K:=K) w w') := by
  apply Subtype.ext
  show (((exteriorPower.map 2 (Matrix.toLin' M) w : KleinW (K:=K)) : KleinEA (K:=K)) *
      ((exteriorPower.map 2 (Matrix.toLin' M) w' : KleinW (K:=K)) : KleinEA (K:=K))) =
    ((exteriorPower.map 4 (Matrix.toLin' M) (kleinWedge (K:=K) w w') : KleinTop (K:=K)) : KleinEA (K:=K))
  rw [← ea_map_eq 2 (Matrix.toLin' M) w, ← ea_map_eq 2 (Matrix.toLin' M) w']
  rw [← map_mul (ExteriorAlgebra.map (Matrix.toLin' M))]
  rw [← ea_map_eq 4 (Matrix.toLin' M) (kleinWedge (K:=K) w w')]
  rfl

lemma kleinB_kleinLin (M : Matrix (Fin 4) (Fin 4) K) (w w' : KleinW (K:=K)) :
    kleinB (K:=K) (kleinLin M w) (kleinLin M w') =
      Matrix.det M * kleinB (K:=K) w w' := by
  unfold kleinB
  rw [kleinWedge_map, kleinVol_map_four_toLin']


/-! The determinant scaling law for the Pluecker quadratic form. -/

lemma kleinBasis_coord_iota2 (a : Fin 2 → KleinSpace (K:=K)) (s : Fin 3 ⊕ Fin 3) :
    (kleinBasis (K:=K)).coord s (exteriorPower.ιMulti K 2 a) =
      Matrix.det (Matrix.of (fun i j : Fin 2 => a i (kPair s j))) := by
  unfold kleinBasis
  rw [Module.Basis.coord_apply, Module.Basis.repr_reindex_apply]
  rw [exteriorPower.basis_repr_apply]
  rw [exteriorPower.ιMultiDual_apply_ιMulti]
  congr 1
  ext i j
  rw [Matrix.of_apply, ← ofFin_kIdx s]
  simp [kleinburgh]

lemma kleinLin_iota2 (M : Matrix (Fin 4) (Fin 4) K) (a : Fin 2 → KleinSpace (K:=K)) :
    kleinLin M (exteriorPower.ιMulti K 2 a) =
      exteriorPower.ιMulti K 2 (fun i => Matrix.toLin' M (a i)) := by
  unfold kleinLin
  rw [exteriorPower.map_apply_ιMulti]
  rfl

lemma kleinQ_iota2 (u v : KleinSpace (K:=K)) :
    kleinQ (K:=K) (exteriorPower.ιMulti K 2 ![u, v]) = 0 := by
  rw [kleinQ_apply]
  simp only [kleinBasis_coord_iota2]
  simp [kPair, Matrix.det_fin_two]
  ring

lemma kleinQ_kleinLin_basis (M : Matrix (Fin 4) (Fin 4) K) (t : Fin 3 ⊕ Fin 3) :
    kleinQ (K:=K) (kleinLin M (kleinBasis (K:=K) t)) = 0 := by
  have ht : kleinBasis (K:=K) t =
      exteriorPower.ιMulti K 2 (fun i : Fin 2 => kleinburgh (K:=K) (kPair t i)) :=
    kleinBasis_pair t
  rw [ht, kleinLin_iota2]
  have h := kleinQ_iota2 (K:=K)
    (Matrix.toLin' M (kleinburgh (K:=K) (kPair t 0)))
    (Matrix.toLin' M (kleinburgh (K:=K) (kPair t 1)))
  convert h using 2
  apply congrArg (exteriorPower.ιMulti K 2)
  funext i
  fin_cases i <;> rfl

lemma kleinQ_kleinLin (M : Matrix (Fin 4) (Fin 4) K) (w : KleinW (K:=K)) :
    kleinQ (K:=K) (kleinLin M w) = Matrix.det M * kleinQ (K:=K) w := by
  let d : KleinW (K:=K) → K := fun x =>
    kleinQ (K:=K) (kleinLin M x) - Matrix.det M * kleinQ (K:=K) x
  have hpoly : ∀ x y : KleinW (K:=K),
      kleinQ (K:=K) (x + y) =
        kleinQ (K:=K) x + kleinQ (K:=K) y + kleinB (K:=K) x y := by
    intro x y
    rw [QuadraticMap.map_add (kleinQ (K:=K)) x y, polar_kleinQ_eq_kleinB]
  have hadd : ∀ x y : KleinW (K:=K), d (x + y) = d x + d y := by
    intro x y
    dsimp [d]
    rw [map_add (kleinLin M), hpoly (kleinLin M x) (kleinLin M y),
        hpoly x y, kleinB_kleinLin M x y]
    ring
  have hsmul : ∀ (a : K) (x : KleinW (K:=K)), d (a • x) = (a * a) * d x := by
    intro a x
    dsimp [d]
    rw [map_smul (kleinLin M) a x,
        QuadraticMap.map_smul (kleinQ (K:=K)) a (kleinLin M x),
        QuadraticMap.map_smul (kleinQ (K:=K)) a x]
    simp only [smul_eq_mul]
    ring
  have hd0 : d 0 = 0 := by simp [d]
  let c : Fin 3 ⊕ Fin 3 → K := fun t => (kleinBasis (K:=K)).repr w t
  have hsum : ∀ s : Finset (Fin 3 ⊕ Fin 3),
      d (∑ t ∈ s, c t • kleinBasis (K:=K) t) =
        ∑ t ∈ s, (c t * c t) * d (kleinBasis (K:=K) t) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hd0]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, hadd, hsmul, ih, Finset.sum_insert ha]
  have hw : w = ∑ t ∈ (Finset.univ : Finset (Fin 3 ⊕ Fin 3)),
      c t • kleinBasis (K:=K) t := by
    rw [Module.Basis.sum_repr (kleinBasis (K:=K)) w]
  have hfinal : d w = 0 := by
    rw [hw, hsum, Finset.sum_eq_zero]
    intro t _
    dsimp [d]
    rw [kleinQ_kleinLin_basis M t, kleinQ_basis t]
    ring
  simpa [d, sub_eq_zero] using hfinal


/-! The special linear group acting on bivectors by the exterior square. -/

lemma kleinExt_one :
    kleinExt (K:=K) (1 : KleinSpace (K:=K) ≃ₗ[K] KleinSpace (K:=K)) = 1 := by
  apply LinearEquiv.ext
  intro w
  change exteriorPower.map 2 ((1 : KleinSpace (K:=K) ≃ₗ[K] KleinSpace (K:=K)) :
    KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K)) w = w
  have h1 : ((1 : KleinSpace (K:=K) ≃ₗ[K] KleinSpace (K:=K)) :
      KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K)) = LinearMap.id := rfl
  rw [h1, exteriorPower.map_id]
  rfl

lemma kleinExt_mul (L M : KleinSpace (K:=K) ≃ₗ[K] KleinSpace (K:=K)) :
    kleinExt (L * M) = kleinExt L * kleinExt M := by
  apply LinearEquiv.ext
  intro w
  change exteriorPower.map 2 ((L * M : KleinSpace (K:=K) ≃ₗ[K] KleinSpace (K:=K)) :
    KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K)) w =
    exteriorPower.map 2 ((L : KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K)))
      (exteriorPower.map 2 ((M : KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K))) w)
  have hmul : ((L * M : KleinSpace (K:=K) ≃ₗ[K] KleinSpace (K:=K)) :
      KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K)) =
      (L : KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K)).comp
        (M : KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K)) := by
    apply LinearMap.ext; intro v; rfl
  rw [hmul, exteriorPower.map_comp]
  rfl

lemma kleinSL_preserve (g : SL(4,K)) (w : KleinW (K:=K)) :
    kleinQ (K:=K) (kleinExt (SpecialLinearGroup.toLin' g) w) = kleinQ (K:=K) w := by
  change kleinQ (K:=K) (exteriorPower.map 2 ((SpecialLinearGroup.toLin' g :
    KleinSpace (K:=K) →ₗ[K] KleinSpace (K:=K))) w) = kleinQ (K:=K) w
  rw [SpecialLinearGroup.toLin'_to_linearMap]
  change kleinQ (K:=K) (kleinLin (g.val) w) = kleinQ (K:=K) w
  rw [kleinQ_kleinLin]
  have hd : (g.val : Matrix (Fin 4) (Fin 4) K).det = 1 := g.property
  rw [hd, one_mul]

noncomputable def kleinSLHom : SL(4,K) →* orth (kleinQ (K:=K)) where
  toFun g := ⟨kleinExt (SpecialLinearGroup.toLin' g), kleinSL_preserve g⟩
  map_one' := by
    apply Subtype.ext
    change kleinExt (SpecialLinearGroup.toLin' (1:SL(4,K))) = 1
    rw [map_one]
    exact kleinExt_one
  map_mul' g h := by
    apply Subtype.ext
    change kleinExt (SpecialLinearGroup.toLin' (g*h)) =
      kleinExt (SpecialLinearGroup.toLin' g) * kleinExt (SpecialLinearGroup.toLin' h)
    rw [map_mul]
    exact kleinExt_mul _ _

end
end HS.AlmostSimple.Quadratic
