import NT.MathematicalPhysics.Aklt.MatrixStateAveraging
import NT.MathematicalPhysics.Aklt.CubeFolner

open Complex Finset Matrix Filter
open scoped BigOperators Matrix ComplexOrder Topology ComplexConjugate

namespace AKLT.LocalAlgebra

variable {I L : Type*} [Fintype I] [DecidableEq I]

noncomputable def squareValue (φ : MatrixState I) (A : Matrix I I ℂ) : ℝ :=
  (φ.eval (Aᴴ*A)).re

theorem squareValue_nonneg (φ : MatrixState I) (A : Matrix I I ℂ) :
    0 ≤ squareValue φ A := (Complex.nonneg_iff.mp (φ.positive A)).1

theorem squareValue_sub_le (φ : MatrixState I) (A B : Matrix I I ℂ) :
    squareValue φ (A-B) ≤ 2*(squareValue φ A+squareValue φ B) := by
  have h := φ.add_square_le A (-B)
  simpa only [squareValue,sub_eq_add_neg,conjTranspose_neg,neg_mul_neg] using h

theorem squareValue_smul_real (φ : MatrixState I) (c : ℝ) (A : Matrix I I ℂ) :
    squareValue φ ((c:ℂ) • A)=c^2*squareValue φ A := by
  have hs : star (c:ℂ)=(c:ℂ) := Complex.conj_ofReal c
  unfold squareValue
  rw [conjTranspose_smul,hs,smul_mul_smul,←Complex.ofReal_mul,map_smul,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,pow_two]

noncomputable def matrixMeanOn (s : Finset L) (A : L → Matrix I I ℂ) : Matrix I I ℂ :=
  ((s.card:ℂ)⁻¹) • ∑ i∈s, A i

/-- For two finite sets of equal size, the error in their matrix means
is controlled by the two sides of their symmetric difference. -/
theorem squareValue_mean_difference [DecidableEq L] (φ : MatrixState I) (s t : Finset L)
    (A : L → Matrix I I ℂ) (D : ℝ) (hc : t.card=s.card)
    (hD : ∀ i, squareValue φ (A i) ≤ D) :
    squareValue φ (matrixMeanOn t A-matrixMeanOn s A) ≤
      2*D*(((t \ s).card/(s.card:ℝ))^2+((s \ t).card/(s.card:ℝ))^2) := by
  classical
  have he : (∑ i∈t, A i)-(∑ i∈s, A i)=(∑ i∈t \ s, A i)-(∑ i∈s \ t, A i) := by
    have ht : t∩s⊆t := Finset.inter_subset_left
    have hs : s∩t⊆s := Finset.inter_subset_left
    have hT := Finset.sum_sdiff ht (f:=A)
    have hS := Finset.sum_sdiff hs (f:=A)
    rw [Finset.sdiff_inter_self_left] at hT hS
    rw [←hT,←hS,Finset.inter_comm t s]
    abel
  unfold matrixMeanOn
  have hreal : (s.card:ℂ)⁻¹=Complex.ofReal ((s.card:ℝ)⁻¹) := by
    simp only [Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [hc,←smul_sub,he,hreal,squareValue_smul_real]
  have ht := MatrixState.sum_square_le_card_sq φ (t \ s) A D (fun i _ => hD i)
  have hs := MatrixState.sum_square_le_card_sq φ (s \ t) A D (fun i _ => hD i)
  calc
    _ ≤ (((s.card:ℝ)⁻¹)^2)* (2*(squareValue φ (∑ i∈t \ s, A i)+squareValue φ (∑ i∈s \ t, A i))) :=
      mul_le_mul_of_nonneg_left (squareValue_sub_le φ _ _) (sq_nonneg _)
    _ ≤ (((s.card:ℝ)⁻¹)^2)* (2*(((t \ s).card:ℝ)^2*D+((s \ t).card:ℝ)^2*D)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ht hs) (by norm_num))
        (sq_nonneg _)
    _ = _ := by simp only [div_eq_mul_inv]; ring

#print axioms squareValue_mean_difference

end AKLT.LocalAlgebra

namespace AKLT.CoarseRegion

open LocalAlgebra

/-- The difference between a cube average of matrix-valued observations
and its fixed translated cube average vanishes in squared state
expectation. The states, finite algebras and matrices may vary with n;
only the single-observation square bound must be uniform. -/
theorem cube_matrix_shift_error_zero (d : ℕ) (w : Base d) (hw : ∀ j, 0 ≤ w j)
    {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    (φ : ∀ n, MatrixState (I n)) (A : ∀ n, Base d → Matrix (I n) (I n) ℂ)
    (D : ℝ) (hD : ∀ n x, squareValue (φ n) (A n x) ≤ D) :
    Tendsto (fun n : ℕ =>
      squareValue (φ n) (matrixMeanOn (shiftedCube d (n+1) w) (A n)-
        matrixMeanOn (cube d (n+1)) (A n))) atTop (𝓝 0) := by
  obtain ⟨hT,hS⟩ := shiftedCube_relative_difference_zero d w hw
  have h := ((hT.pow 2).add (hS.pow 2)).const_mul (2*D)
  have hlim : Tendsto (fun n : ℕ =>
        2*D*((((shiftedCube d (n+1) w \ cube d (n+1)).card:ℝ)/(cube d (n+1)).card)^2+
          (((cube d (n+1) \ shiftedCube d (n+1) w).card:ℝ)/(cube d (n+1)).card)^2))
        atTop (𝓝 0) := by simpa using h
  apply squeeze_zero (fun n => squareValue_nonneg (φ n) _) ?_ hlim
  intro n
  exact squareValue_mean_difference (φ n) (cube d (n+1)) (shiftedCube d (n+1) w) (A n) D
    (shiftedCube_card d (n+1) w) (hD n)

#print axioms cube_matrix_shift_error_zero

end AKLT.CoarseRegion

namespace AKLT.LocalAlgebra

variable {I L : Type*} [Fintype I] [DecidableEq I]

theorem squareValue_matrixMeanOn_le (φ : MatrixState I) (s : Finset L) (hs : s.Nonempty)
    (A : L → Matrix I I ℂ) :
    squareValue φ (matrixMeanOn s A) ≤ (∑ i∈s, squareValue φ (A i))/(s.card:ℝ) := by
  have hcard : 0<Fintype.card (↥s) := by simpa using Finset.card_pos.mpr hs
  have h := φ.square_mean_le_mean_square (fun j : ↥s => A j.val) hcard
  have hm : (∑ j : ↥s, A j.val)=∑ j∈s, A j := Finset.sum_attach s A
  have hsq : (∑ j : ↥s, squareValue φ (A j.val))=∑ j∈s, squareValue φ (A j) :=
    Finset.sum_attach s (fun j => squareValue φ (A j))
  change squareValue φ (((Fintype.card (↥s):ℂ)⁻¹) • ∑ j : ↥s, A j.val) ≤
    (∑ j : ↥s, squareValue φ (A j.val))/(Fintype.card (↥s):ℝ) at h
  simpa only [Fintype.card_coe,hm,hsq,matrixMeanOn] using h

end AKLT.LocalAlgebra

namespace AKLT.CoarseRegion

open LocalAlgebra

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Smoothing a coarse cube by a fixed list of offsets. -/
noncomputable def smoothedCubeMatrix (d N B : ℕ) (off : Fin B → Base d)
    (A : Base d → Matrix I I ℂ) : Matrix I I ℂ :=
  ((B:ℂ)⁻¹) • ∑ i, matrixMeanOn (shiftedCube d N (off i)) A

omit [Fintype I] [DecidableEq I] in
/-- Interchanging the two finite sums: smoothing can be read either
as a mean of shifted cube means or as a cube mean of translated blocks. -/
theorem smoothedCubeMatrix_eq_block_mean (d N B : ℕ) (off : Fin B → Base d)
    (A : Base d → Matrix I I ℂ) :
    smoothedCubeMatrix d N B off A =
      matrixMeanOn (cube d N) (fun w => ((B:ℂ)⁻¹) • ∑ i, A (w+off i)) := by
  let C := cube d N
  have he (i : Fin B) : matrixMeanOn (shiftedCube d N (off i)) A =
      ((C.card:ℂ)⁻¹) • ∑ w∈C, A (w+off i) := by
    rw [matrixMeanOn,shiftedCube_card]
    unfold shiftedCube
    rw [Finset.sum_map]
    congr 1
    apply sum_congr rfl
    intro w _
    change A (off i+w)=A (w+off i)
    rw [add_comm]
  unfold smoothedCubeMatrix
  simp_rw [he]
  unfold matrixMeanOn
  rw [←smul_sum,smul_smul,←smul_sum,smul_smul,mul_comm ((B:ℂ)⁻¹)]
  congr 1
  exact sum_comm

/-- For a fixed nonempty block the squared smoothing error tends to
zero, uniformly over finite common algebras and states with the
given one-site square bound. -/
theorem cube_matrix_smoothing_error_zero (d B : ℕ) (hB : 0<B)
    (off : Fin B → Base d) (ho : ∀ i j, 0 ≤ off i j)
    {J : ℕ → Type*} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    (φ : ∀ n, MatrixState (J n)) (A : ∀ n, Base d → Matrix (J n) (J n) ℂ)
    (D : ℝ) (hD : ∀ n x, squareValue (φ n) (A n x) ≤ D) :
    Tendsto (fun n : ℕ => squareValue (φ n)
      (smoothedCubeMatrix d (n+1) B off (A n)-matrixMeanOn (cube d (n+1)) (A n))) atTop (𝓝 0) := by
  let E (n : ℕ) (i : Fin B) :=
    matrixMeanOn (shiftedCube d (n+1) (off i)) (A n)-matrixMeanOn (cube d (n+1)) (A n)
  have he (i : Fin B) : Tendsto (fun n => squareValue (φ n) (E n i)) atTop (𝓝 0) :=
    cube_matrix_shift_error_zero d (off i) (ho i) φ A D hD
  have hl : Tendsto (fun n : ℕ => (∑ i : Fin B, squareValue (φ n) (E n i))/(B:ℝ))
      atTop (𝓝 0) := by
    have hh := (tendsto_finset_sum (Finset.univ : Finset (Fin B)) (fun i _ => he i)).div_const (B:ℝ)
    simpa using hh
  apply squeeze_zero (fun n => squareValue_nonneg (φ n) _) ?_ hl
  intro n
  have hs : smoothedCubeMatrix d (n+1) B off (A n)-matrixMeanOn (cube d (n+1)) (A n) =
      ((B:ℂ)⁻¹) • ∑ i : Fin B, E n i := by
    have hB₀ : (B:ℂ)≠0 := Nat.cast_ne_zero.mpr hB.ne'
    unfold smoothedCubeMatrix E
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,smul_sub,
      ←Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ hB₀,one_smul]
  rw [hs]
  have h := (φ n).square_mean_le_mean_square (E n) (by simpa using hB)
  simpa only [Fintype.card_fin,squareValue] using h

/-- The boundary estimate plus Jensen reduces squared magnetization to
small empirical squared expectations of fixed translated blocks. -/
theorem eventually_cube_mean_square_le_of_block_bound (d B : ℕ) (hB : 0<B)
    (off : Fin B → Base d) (ho : ∀ i j, 0 ≤ off i j)
    {J : ℕ → Type*} [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)]
    (φ : ∀ n, MatrixState (J n)) (A : ∀ n, Base d → Matrix (J n) (J n) ℂ)
    (D ε δ : ℝ) (hδ : 0<δ)
    (hD : ∀ n x, squareValue (φ n) (A n x) ≤ D)
    (hBavg : ∀ᶠ n : ℕ in atTop,
      (∑ w∈cube d (n+1), squareValue (φ n) (((B:ℂ)⁻¹) • ∑ i, A n (w+off i))) /
        ((cube d (n+1)).card:ℝ) ≤ ε) :
    ∀ᶠ n : ℕ in atTop, squareValue (φ n) (matrixMeanOn (cube d (n+1)) (A n)) ≤ 2*ε+δ := by
  have hlim := cube_matrix_smoothing_error_zero d B hB off ho φ A D hD
  have hδ' : ∀ᶠ n : ℕ in atTop, squareValue (φ n)
      (smoothedCubeMatrix d (n+1) B off (A n)-matrixMeanOn (cube d (n+1)) (A n)) < δ/2 :=
    (tendsto_order.mp hlim).2 _ (by linarith)
  filter_upwards [hBavg,hδ'] with n hn hErr
  let C := cube d (n+1)
  let Y := smoothedCubeMatrix d (n+1) B off (A n)
  let M := matrixMeanOn C (A n)
  have hC : C.Nonempty := by
    apply Finset.card_pos.mp
    unfold C
    rw [cube_card]
    exact Nat.pow_pos (Nat.succ_pos n)
  have hY : squareValue (φ n) Y ≤ ε := by
    have he := squareValue_matrixMeanOn_le (φ n) C hC
      (fun w => ((B:ℂ)⁻¹) • ∑ i, A n (w+off i))
    exact ((smoothedCubeMatrix_eq_block_mean d (n+1) B off (A n)).symm ▸ he).trans hn
  have he := squareValue_sub_le (φ n) Y (Y-M)
  have ht : Y-(Y-M)=M := by abel
  rw [ht] at he
  exact he.trans (by change squareValue (φ n) (Y-M)<δ/2 at hErr; linarith)

#print axioms smoothedCubeMatrix_eq_block_mean
#print axioms cube_matrix_smoothing_error_zero
#print axioms eventually_cube_mean_square_le_of_block_bound

end AKLT.CoarseRegion
