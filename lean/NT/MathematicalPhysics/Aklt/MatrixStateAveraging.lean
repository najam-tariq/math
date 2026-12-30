import NT.MathematicalPhysics.Aklt.FiniteBlockSquare

open Complex Finset Matrix
open scoped BigOperators Matrix ComplexOrder

namespace AKLT.LocalAlgebra

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- Square of the finite average is bounded by the average of the
squares, for an arbitrary matrix state and without commutativity
of the averaged matrices. -/
theorem MatrixState.square_mean_le_mean_square (φ : MatrixState I) (A : J → Matrix I I ℂ)
    (hJ : 0<Fintype.card J) :
    let μ := ((Fintype.card J:ℂ)⁻¹) • ∑ j, A j
    (φ.eval (μᴴ*μ)).re ≤ (∑ j, (φ.eval ((A j)ᴴ*A j)).re)/(Fintype.card J:ℝ) := by
  dsimp only
  let C : ℂ := Fintype.card J
  let μ : Matrix I I ℂ := C⁻¹ • ∑ j, A j
  have hcr : (0:ℝ)<Fintype.card J := by exact_mod_cast hJ
  have hc : C≠0 := Nat.cast_ne_zero.mpr hJ.ne'
  have hS : ∑ j, A j = C • μ := by
    change _ = C • (C⁻¹ • ∑ j, A j)
    rw [smul_smul,mul_inv_cancel₀ hc,one_smul]
  have hstar : star C=C := by simp [C]
  have hSM : ∑ j, (A j)ᴴ = C • μᴴ := by
    rw [←conjTranspose_sum,hS,conjTranspose_smul,hstar]
  have h1 : ∑ j, (A j)ᴴ*μ = C • (μᴴ*μ) := by
    rw [←Matrix.sum_mul,hSM,smul_mul_assoc]
  have h2 : ∑ j, μᴴ*A j = C • (μᴴ*μ) := by
    rw [←Matrix.mul_sum,hS,mul_smul_comm]
  have h3 : (∑ _j : J, μᴴ*μ)=C • (μᴴ*μ) := by
    rw [sum_const,card_univ]
    exact (Nat.cast_smul_eq_nsmul ℂ (Fintype.card J) (μᴴ*μ)).symm
  have hvar : 0 ≤ ∑ j, (φ.eval ((A j-μ)ᴴ*(A j-μ))).re :=
    sum_nonneg (fun j _ => (Complex.nonneg_iff.mp (φ.positive (A j-μ))).1)
  have hexp (j : J) : (A j-μ)ᴴ*(A j-μ)=
      ((A j)ᴴ*A j-(A j)ᴴ*μ)-μᴴ*A j+μᴴ*μ := by
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub]
    abel
  simp_rw [hexp] at hvar
  rw [←Complex.re_sum,←map_sum,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,h1,h2,h3] at hvar
  have hId : ((∑ j, (A j)ᴴ*A j)-C • (μᴴ*μ))-C • (μᴴ*μ)+C • (μᴴ*μ)
      = (∑ j, (A j)ᴴ*A j)-C • (μᴴ*μ) := by abel
  rw [hId,map_sub,Complex.sub_re,map_smul,smul_eq_mul,Complex.mul_re] at hvar
  have hCim : C.im=0 := by simp [C]
  have hCre : C.re=(Fintype.card J:ℝ) := by simp [C]
  rw [hCim,hCre,zero_mul,sub_zero,map_sum,Complex.re_sum] at hvar
  change (φ.eval (μᴴ*μ)).re≤_
  apply (le_div_iff₀ hcr).mpr
  linarith

/-- A two-term squared bound in a state, valid for noncommuting
operators. Used to control the smoothing error at the boundary. -/
theorem MatrixState.add_square_le (φ : MatrixState I) (A B : Matrix I I ℂ) :
    (φ.eval ((A+B)ᴴ*(A+B))).re ≤
      2*((φ.eval (Aᴴ*A)).re+(φ.eval (Bᴴ*B)).re) := by
  have h := (Complex.nonneg_iff.mp (φ.positive (A-B))).1
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    map_sub,map_sub,map_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re] at h
  rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    map_add,map_add,map_add,Complex.add_re,Complex.add_re,Complex.add_re]
  linarith

#print axioms MatrixState.square_mean_le_mean_square
#print axioms MatrixState.add_square_le

/-- A sum of k observables with individual square expectations at most
D has square expectation at most k² D. Includes the empty sum. -/
theorem MatrixState.sum_square_le_card_sq {L : Type*} (φ : MatrixState I)
    (s : Finset L) (A : L → Matrix I I ℂ) (D : ℝ)
    (hD : ∀ i∈s, (φ.eval ((A i)ᴴ*A i)).re≤D) :
    (φ.eval ((∑ i∈s, A i)ᴴ*(∑ i∈s, A i))).re≤(s.card:ℝ)^2*D := by
  classical
  by_cases hs : s.Nonempty
  · let B := ∑ i∈s, A i
    let q : ℝ := s.card
    have hq : 0<q := by
      change (0:ℝ)<(s.card:ℝ)
      exact_mod_cast Finset.card_pos.mpr hs
    have hJ : 0<Fintype.card (↥s) := by simpa using Finset.card_pos.mpr hs
    have hh := φ.square_mean_le_mean_square (fun i : ↥s => A i.val) hJ
    dsimp only at hh
    simp only [Fintype.card_coe] at hh
    have hB : (∑ i : ↥s, A i.val)=B := Finset.sum_attach _ _
    have hE : (∑ i : ↥s, (φ.eval ((A i.val)ᴴ*A i.val)).re)=
        ∑ i∈s, (φ.eval ((A i)ᴴ*A i)).re :=
      Finset.sum_attach s (fun i : L => (φ.eval ((A i)ᴴ*A i)).re)
    rw [hB,hE] at hh
    change (φ.eval (((q:ℂ)⁻¹ • B)ᴴ*((q:ℂ)⁻¹ • B))).re ≤
      (∑ i∈s, (φ.eval ((A i)ᴴ*A i)).re)/q at hh
    have he : ((q:ℂ)⁻¹ • B)ᴴ*((q:ℂ)⁻¹ • B) =
        (((q⁻¹)^2:ℝ):ℂ) • (Bᴴ*B) := by
      rw [conjTranspose_smul,←Complex.ofReal_inv]
      have hstar : star (Complex.ofReal q⁻¹)=Complex.ofReal q⁻¹ := by simp
      rw [hstar,smul_mul_smul,pow_two,Complex.ofReal_mul]
    rw [he,map_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
    have hsum : ∑ i∈s, (φ.eval ((A i)ᴴ*A i)).re≤q*D := by
      calc
        _ ≤ ∑ _i∈s, D := sum_le_sum hD
        _ = _ := by simp [q,nsmul_eq_mul]
    change (φ.eval (Bᴴ*B)).re≤q^2*D
    calc
      _ = q^2*((q⁻¹)^2*(φ.eval (Bᴴ*B)).re) := by field_simp
      _ ≤ q^2*((∑ i∈s, (φ.eval ((A i)ᴴ*A i)).re)/q) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = q*(∑ i∈s, (φ.eval ((A i)ᴴ*A i)).re) := by field_simp
      _ ≤ q*(q*D) := mul_le_mul_of_nonneg_left hsum hq.le
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

#print axioms MatrixState.sum_square_le_card_sq

end AKLT.LocalAlgebra
