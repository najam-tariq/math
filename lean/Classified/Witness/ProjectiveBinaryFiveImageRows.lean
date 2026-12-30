module

public import Witness.ProjectiveBinaryFiveNormalizedTable

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.BinaryFiveOrbitRows

open BinaryFiveBits

private theorem raw_pow_eq_one (g : BinarySL 5) (n : ℕ) :
    g^n=1 ↔ g.val^n=1 := by
  constructor
  · exact fun h => congrArg (fun x : BinarySL 5 => x.val) h
  · exact fun h => Subtype.ext h

theorem companion_row_of_order (a : Fin 4 → K) (h : (binaryFiveCompanion a)^31=1) :
    ∃ i : Fin 6, binaryFiveCompanion a = groupRows i := by
  obtain ⟨i,hi⟩ := companion_code a
  have ht : thirtyFirst (allCodes i) = BinaryFiveBits.one := by
    apply decode_injective
    rw [decode_thirtyFirst,decode_one,hi]
    exact (raw_pow_eq_one (binaryFiveCompanion a) 31).mp h
  obtain ⟨j,hj⟩ := code_order_thirtyOne i ht
  exact ⟨j,Subtype.ext (hi.symm.trans (hj ▸ code_decode j))⟩

theorem orbit_decode (j : Fin 2) (n : Fin 31) :
    decode (orbit j n) = (MulAut.conj ((first j)^n.val) (second j)).val := by
  refine Fin.induction ?_ (fun i ih => ?_) n
  · simpa using code_orbit_zero j
  · have hstep : (first j).val * decode (orbit j i.castSucc) =
        decode (orbit j i.succ) * (first j).val := by
      simpa only [decode_mul,code_decode,first] using
        congrArg decode (code_orbit_step j i)
    have hi : (first j).val * ((first j)⁻¹).val = (1 : Mat) := by
      change (first j * (first j)⁻¹).val = (1:BinarySL 5).val
      rw [mul_inv_cancel]
    calc
      decode (orbit j i.succ) =
          decode (orbit j i.succ) * (first j).val * ((first j)⁻¹).val := by
        rw [Matrix.mul_assoc,hi,Matrix.mul_one]
      _ = (first j).val * decode (orbit j i.castSucc) * ((first j)⁻¹).val := by rw [hstep]
      _ = (MulAut.conj (first j) (MulAut.conj ((first j)^i.val) (second j))).val := by
        rw [ih]
        rfl
      _ = (MulAut.conj ((first j)^i.succ.val) (second j)).val := by
        rw [← MulAut.mul_apply,← map_mul,Fin.val_succ,pow_succ']

private theorem code_eq_one (C : Code) : C = BinaryFiveBits.one ↔ decode C = 1 := by
  rw [← decode_one]
  exact ⟨congrArg decode,fun h => decode_injective h⟩

set_option maxHeartbeats 2000000 in
theorem binaryFive_normalized_pair (a : Fin 4 → K) (B : BinarySL 5)
    (hA : (binaryFiveCompanion a)^31=1)
    (hRank : ∃ u v : Fin 5 → K, u≠0 ∧ v≠0 ∧ v ⬝ᵥ u = 0 ∧ B.val=1+vecMulVec u v)
    (h6 : (binaryFiveCompanion a*B)^6=1)
    (h2 : (binaryFiveCompanion a*B)^2≠1)
    (h3 : (binaryFiveCompanion a*B)^3≠1)
    (h15 : ((binaryFiveCompanion a)^4*B)^15=1)
    (h3' : ((binaryFiveCompanion a)^4*B)^3≠1)
    (h5 : ((binaryFiveCompanion a)^4*B)^5≠1) :
    ∃ (j : Fin 2) (n : Fin 31), binaryFiveCompanion a = first j ∧
      B = MulAut.conj ((first j)^n.val) (second j) := by
  obtain ⟨i,hi⟩ := companion_row_of_order a hA
  obtain ⟨x,y,hx,hy,hxy,hB⟩ := hRank
  obtain ⟨u,rfl⟩ := vector_surj x
  obtain ⟨v,rfl⟩ := vector_surj y
  have hu : u≠0 := fun h => hx (h.symm ▸ vector_zero)
  have hv : v≠0 := fun h => hy (h.symm ▸ vector_zero)
  have hp : pairing u v = false := F_injective ((pairing_field u v).trans hxy)
  let T := transvection u v
  let X := mul (codes i) T
  let Y := mul (code4 i) T
  have ht : decode T = B.val := (decode_transvection u v).trans hB.symm
  have hX : decode X = (binaryFiveCompanion a * B).val := by
    change decode (mul (codes i) T) = _
    rw [decode_mul,code_decode,ht,← hi]
    rfl
  have hY : decode Y = ((binaryFiveCompanion a)^4 * B).val := by
    change decode (mul (code4 i) T) = _
    rw [decode_mul,code4_eq,decode_sq,decode_sq,← pow_mul,code_decode,ht,← hi]
    rfl
  have eX (e : Code) (n : ℕ) (he : decode e = (decode X)^n) :
      e=BinaryFiveBits.one ↔ (binaryFiveCompanion a*B)^n=1 := by
    rw [code_eq_one,he,hX,raw_pow_eq_one]
  have eY (e : Code) (n : ℕ) (he : decode e = (decode Y)^n) :
      e=BinaryFiveBits.one ↔ ((binaryFiveCompanion a)^4*B)^n=1 := by
    rw [code_eq_one,he,hY,raw_pow_eq_one]
  have hOK : eligible i u v :=
    ⟨hu,hv,hp,(eX _ _ (decode_sixth X)).mpr h6,mt (eX _ _ (decode_sq X)).mp h2,
      mt (eX _ _ (decode_cube X)).mp h3,(eY _ _ (decode_fifteenth Y)).mpr h15,
      mt (eY _ _ (decode_cube Y)).mp h3',mt (eY _ _ (decode_fifth Y)).mp h5⟩
  obtain ⟨j,n,hj,hn⟩ := normalized_table i u v hOK
  refine ⟨j,n,hi.trans (hj ▸ rfl),Subtype.ext ?_⟩
  exact ht.symm.trans ((congrArg decode hn).trans (orbit_decode j n))

#print axioms orbit_decode
#print axioms binaryFive_normalized_pair
end HS.AlmostSimple.BinaryFiveOrbitRows
