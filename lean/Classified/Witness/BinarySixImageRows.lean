module

public import Witness.BinarySixNormalizedTable
public import Witness.BinarySixCompanionData

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.BinarySixOrbitRows

open BinarySixBits

open BinarySixSinger

def groupRows : Fin 6 → BinarySL 6 := ![blockCompanion ![0,0,1,0],blockCompanion ![0,1,0,0],blockCompanion ![0,1,1,1],blockCompanion ![1,0,1,1],blockCompanion ![1,1,0,1],blockCompanion ![1,1,1,0]]

def first (i : Fin 2) : BinarySL 6 := groupRows (chosen i)

private def second0 : BinarySL 6 := ⟨!![1,0,0,0,0,0;0,1,0,0,0,0;0,0,1,0,0,0;0,0,0,1,0,0;0,1,1,0,0,1;0,1,1,0,1,0],by decide +kernel⟩
private def second1 : BinarySL 6 := ⟨!![1,0,0,0,0,0;0,1,0,0,0,0;0,0,1,0,0,0;0,0,0,1,0,0;0,0,0,0,0,1;0,0,0,0,1,0],by decide +kernel⟩
def second : Fin 2 → BinarySL 6 := ![second0,second1]

set_option maxRecDepth 30000 in
theorem code_decode : ∀ i : Fin 6, decode (codes i) = (groupRows i).val := by decide +kernel

theorem code_orbit_zero : ∀ j : Fin 2, decode (orbit j 0) = (second j).val := by decide +kernel

set_option maxRecDepth 30000 in
theorem companion_code : ∀ a : Fin 4 → ZMod 2, ∃ i : Fin 16,
    decode (allCodes i) = (blockCompanion a).val := by decide +kernel

private theorem raw_pow_eq_one (g : BinarySL 6) (n : ℕ) :
    g^n=1 ↔ g.val^n=1 := by
  constructor
  · exact fun h => congrArg (fun x : BinarySL 6 => x.val) h
  · exact fun h => Subtype.ext h

theorem companion_row_of_order (a : Fin 4 → K) (h : (blockCompanion a)^31=1) :
    ∃ i : Fin 6, blockCompanion a = groupRows i := by
  obtain ⟨i,hi⟩ := companion_code a
  have ht : thirtyFirst (allCodes i) = BinarySixBits.one := by
    apply decode_injective
    rw [decode_thirtyFirst,decode_one,hi]
    exact (raw_pow_eq_one (blockCompanion a) 31).mp h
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
    have hi : (first j).val * ((first j)⁻¹).val = (1 : BinarySixBits.Mat) := by
      change (first j * (first j)⁻¹).val = (1:BinarySL 6).val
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

private theorem code_eq_one (C : Code) : C = BinarySixBits.one ↔ decode C = 1 := by
  rw [← decode_one]
  exact ⟨congrArg decode,fun h => decode_injective h⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem binarySix_normalized_pair (a : Fin 4 → K) (B : BinarySL 6)
    (hA : (blockCompanion a)^31=1)
    (hRank : ∃ u v : Fin 6 → K, u≠0 ∧ v≠0 ∧ v ⬝ᵥ u = 0 ∧ B.val=1+vecMulVec u v)
    (h15 : (blockCompanion a*B)^15=1)
    (h3 : (blockCompanion a*B)^3≠1)
    (h5 : (blockCompanion a*B)^5≠1)
    (h21 : ((blockCompanion a)^4*B)^21=1)
    (h3' : ((blockCompanion a)^4*B)^3≠1)
    (h7 : ((blockCompanion a)^4*B)^7≠1) :
    ∃ (j : Fin 2) (n : Fin 31), blockCompanion a = first j ∧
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
  have hX : decode X = (blockCompanion a * B).val := by
    change decode (mul (codes i) T) = _
    rw [decode_mul,code_decode,ht,← hi]
    rfl
  have hY : decode Y = ((blockCompanion a)^4 * B).val := by
    change decode (mul (code4 i) T) = _
    rw [decode_mul,code4_eq,decode_sq,decode_sq,← pow_mul,code_decode,ht,← hi]
    rfl
  have eX (e : Code) (n : ℕ) (he : decode e = (decode X)^n) :
      e=BinarySixBits.one ↔ (blockCompanion a*B)^n=1 := by
    rw [code_eq_one,he,hX,raw_pow_eq_one]
  have eY (e : Code) (n : ℕ) (he : decode e = (decode Y)^n) :
      e=BinarySixBits.one ↔ ((blockCompanion a)^4*B)^n=1 := by
    rw [code_eq_one,he,hY,raw_pow_eq_one]
  have hOK : eligible i u v :=
    ⟨hu,hv,hp,(eX _ _ (decode_fifteenth X)).mpr h15,mt (eX _ _ (decode_cube X)).mp h3,
      mt (eX _ _ (decode_fifth X)).mp h5,(eY _ _ (decode_twentyFirst Y)).mpr h21,
      mt (eY _ _ (decode_cube Y)).mp h3',mt (eY _ _ (decode_seventh Y)).mp h7⟩
  obtain ⟨j,n,hj,hn⟩ := normalized_table i u v hOK
  refine ⟨j,n,hi.trans (hj ▸ rfl),Subtype.ext ?_⟩
  exact ht.symm.trans ((congrArg decode hn).trans (orbit_decode j n))

#print axioms orbit_decode
#print axioms binarySix_normalized_pair
end HS.AlmostSimple.BinarySixOrbitRows
