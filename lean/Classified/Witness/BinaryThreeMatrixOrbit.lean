module

public import Witness.ProjectiveThreeTwoSimple
public import Witness.BinaryRankOneGroup

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.BinaryThreeMatrixOrbit

abbrev K := ZMod 2
abbrev Small := Matrix (Fin 3) (Fin 3) K
abbrev V := Fin 3 → K
private def P : Subgroup (BinarySL 3) := Subgroup.zpowers threeTwoA

private theorem cardP : Nat.card P=7 :=
  (Nat.card_zpowers threeTwoA).trans order_threeTwoA

private theorem singer_moves : ∀ x y : V, x≠0 → y≠0 →
    ∃ n : Fin 7, (threeTwoA^n.val).val *ᵥ x=y := by decide +kernel

private theorem cyclic_moves (a : P) (ha : a.val≠1) (x y : V) (hx : x≠0) (hy : y≠0) :
    ∃ n : ℕ, (a.val^n).val *ᵥ x=y := by
  have hd : orderOf a.val ∣ 7 := order_threeTwoA ▸ orderOf_dvd_of_mem_zpowers a.property
  have ho : orderOf a.val=7 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd).resolve_left
      (fun h => ha (orderOf_eq_one_iff.mp h))
  have hP : Subgroup.zpowers a.val = P := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr a.property)
    rw [Nat.card_zpowers,ho,cardP]
  obtain ⟨i,hi⟩ := singer_moves x y hx hy
  have hm : threeTwoA^i.val ∈ Subgroup.zpowers a.val :=
    hP.symm ▸ Subgroup.npow_mem_zpowers threeTwoA i.val
  obtain ⟨k,hk⟩ := mem_powers_iff_mem_zpowers.mpr hm
  change a.val^k=threeTwoA^i.val at hk
  exact ⟨k,by rw [hk,hi]⟩

private theorem raw_pow_mulVec (g : BinarySL 3) (k : ℕ) (x : V) :
    (g^(k+1)).val *ᵥ x = g.val *ᵥ ((g^k).val *ᵥ x) := by
  rw [pow_succ',Matrix.mulVec_mulVec]
  rfl

private theorem zero_of_mulVec_zero (M : Small) (h : ∀ x : V, M *ᵥ x=0) : M=0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  exact (h _).trans (Matrix.zero_mulVec _).symm

private theorem singular_stabilizer (M : Small) (hM : M≠0)
    (hz : ∃ x : V, x≠0 ∧ M *ᵥ x=0)
    (a b : P) (h : a.val.val*M=M*b.val.val) : a=1 ∧ b=1 := by
  have hb : b.val=1 := by
    by_contra hne
    obtain ⟨x,hx,hM0⟩ := hz
    have step (w : V) (hw : M *ᵥ w=0) : M *ᵥ (b.val.val *ᵥ w)=0 := by
      rw [Matrix.mulVec_mulVec,← h,← Matrix.mulVec_mulVec,hw,Matrix.mulVec_zero]
    have all (k : ℕ) : M *ᵥ ((b.val^k).val *ᵥ x)=0 := by
      induction k with
      | zero => simpa using hM0
      | succ k ih => rw [raw_pow_mulVec]; exact step _ ih
    apply hM (zero_of_mulVec_zero M ?_)
    intro y
    by_cases hy : y=0
    · simp [hy]
    · obtain ⟨k,hk⟩ := cyclic_moves b hne x y hx hy
      simpa only [hk] using all k
  have ha : a.val=1 := by
    by_contra hne
    rw [hb] at h
    change a.val.val*M=M*(1:Small) at h
    rw [Matrix.mul_one] at h
    obtain ⟨x,hx⟩ : ∃ x : V, M *ᵥ x≠0 := by
      by_contra! hall
      exact hM (zero_of_mulVec_zero M hall)
    let y := M *ᵥ x
    have hf : a.val.val *ᵥ y=y := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec,h]
    have hpow (k : ℕ) : (a.val^k).val *ᵥ y=y := by
      induction k with
      | zero => simp
      | succ k ih => rw [raw_pow_mulVec,ih,hf]
    have eqAll (z : V) (hz : z≠0) : y=z := by
      obtain ⟨k,hk⟩ := cyclic_moves a hne y z hx hz
      exact (hpow k).symm.trans hk
    have h0 := eqAll (Pi.single 0 1) (by decide)
    have h1 := eqAll (Pi.single 1 1) (by decide)
    exact (by decide : (Pi.single 0 (1:K) : V) ≠ Pi.single 1 1) (h0.symm.trans h1)
  exact ⟨Subtype.ext ha,Subtype.ext hb⟩

def reach (M : Small) : Set Small := {X | ∃ a b : BinarySL 3, X=a.val*M*b.val}

private theorem finSL3 : Nat.card (BinarySL 3) = 168 := slThreeTwo_card

/-- Every nonzero matrix has at least 49 images under left and right
multiplication by the actual two binary rank-three groups. -/
theorem reach_ncard_ge (M : Small) (hM : M≠0) : 49 ≤ (reach M).ncard := by
  classical
  by_cases hsing : ∃ x : V, x≠0 ∧ M *ᵥ x=0
  · let f (x : P×P) : reach M := ⟨x.1.val.val*M*x.2.val.val, ⟨x.1.val,x.2.val,rfl⟩⟩
    have hf : Function.Injective f := by
      rintro ⟨a,b⟩ ⟨c,d⟩ he
      have hz : a.val.val*M*b.val.val=c.val.val*M*d.val.val :=
        congrArg (fun z : reach M => z.val) he
      let t := c⁻¹*a
      let u := d*b⁻¹
      have hs := congrArg (fun Z : Small => (c.val⁻¹).val*Z*(b.val⁻¹).val) hz
      simp only [Matrix.mul_assoc,BinaryRankOne.raw_mul_inv,Matrix.mul_one] at hs
      rw [← Matrix.mul_assoc (c.val⁻¹).val c.val.val,BinaryRankOne.raw_inv_mul,Matrix.one_mul] at hs
      have hstab : t.val.val*M=M*u.val.val := by
        change ((c.val⁻¹).val*a.val.val)*M = M*(d.val.val*(b.val⁻¹).val)
        simpa only [Matrix.mul_assoc] using hs
      obtain ⟨h₁,h₂⟩ := singular_stabilizer M hM hsing t u hstab
      have hac : a=c := by simpa [t] using (congrArg (fun z : P => c*z) h₁)
      have hbd : b=d := by simpa [u] using (congrArg (fun z : P => z*b) h₂).symm
      exact Prod.ext hac hbd
    have hl := Nat.card_le_card_of_injective f hf
    rw [Nat.card_prod,cardP,Nat.card_coe_set_eq] at hl
    exact hl
  · have hinj : Function.Injective M.mulVec := by
      intro x y h
      apply sub_eq_zero.mp
      by_contra hn
      exact hsing ⟨x-y,hn,by rw [mulVec_sub,h,sub_self]⟩
    have hsurj := Finite.injective_iff_surjective.mp hinj
    let f (a : BinarySL 3) : reach M := ⟨a.val*M,⟨a,1,by simp⟩⟩
    have hf : Function.Injective f := by
      intro a b h
      have he : a.val*M=b.val*M := congrArg (fun z : reach M => z.val) h
      apply Subtype.ext
      apply Matrix.ext_of_mulVec_single
      intro i
      obtain ⟨x,hx⟩ := hsurj (Pi.single i 1)
      rw [← hx,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,he]
    have hl := Nat.card_le_card_of_injective f hf
    rw [finSL3,Nat.card_coe_set_eq] at hl
    exact (by decide : (49:ℕ) ≤ 168).trans hl

#print axioms reach_ncard_ge
end HS.AlmostSimple.BinaryThreeMatrixOrbit
