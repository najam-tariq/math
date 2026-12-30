import NT.QuantumInformation.LocalRanks.HaarTailBound

open Matrix Set MeasureTheory
open scoped Matrix ENNReal
namespace SeparableVolume
noncomputable section
set_option linter.unusedSectionVars false

variable {A D J : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype J] [DecidableEq J] [Nonempty J]

abbrev FullU (A D : Type*) [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D] := MatU (A×D)

theorem actOnSubspace_fixes_outliers (E : Matrix (A×D) J ℂ) (hE : Eᴴ*E=1)
    (Q : DensityMatrix A D) (hQ : Q*E=0) (hHerm : Qᴴ=Q) (V : MatU J) :
    (actOnSubspace E hE V : DensityMatrix A D)*Q*(actOnSubspace E hE V : DensityMatrix A D)ᴴ=Q := by
  let R := (actOnSubspace E hE V : DensityMatrix A D)
  have hQ' : Eᴴ*Q=0 := by
    have h := congrArg Matrix.conjTranspose hQ
    simpa only [Matrix.conjTranspose_mul,hHerm,Matrix.conjTranspose_zero] using h
  have h₁ : R*Q=Q := by
    change (1-E*Eᴴ+E*(V:Matrix J J ℂ)*Eᴴ)*Q=Q
    simp [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc,hQ']
  have h₂ : Q*Rᴴ=Q := by
    have h := congrArg Matrix.conjTranspose h₁
    simpa only [Matrix.conjTranspose_mul,hHerm] using h
  change R*Q*Rᴴ=Q
  rw [h₁,h₂]

def fullOrbit (M : DensityMatrix A D) (U : FullU A D) : DensityMatrix A D :=
  (U:DensityMatrix A D)*M*(U:DensityMatrix A D)ᴴ

lemma continuous_fullOrbit (M : DensityMatrix A D) : Continuous (fullOrbit M) := by
  have h : Continuous (fun U : FullU A D => (U:DensityMatrix A D)) := continuous_subtype_val
  exact (h.matrix_mul continuous_const).matrix_mul h.matrix_conjTranspose

theorem rotated_fullOrbit (E : Matrix (A×D) J ℂ) (hE : Eᴴ*E=1)
    (Q : DensityMatrix A D) (hQ : Q*E=0) (hHerm : Qᴴ=Q)
    (a : J→ℝ) (U : FullU A D) (V : MatU J) :
    fullOrbit (Q+tailSpectrum E a) (U*actOnSubspace E hE V) =
      orbitState ((U:DensityMatrix A D)*E) (fullOrbit Q U) a V := by
  let u := (U:DensityMatrix A D)
  let R := (actOnSubspace E hE V : DensityMatrix A D)
  let v := (V:Matrix J J ℂ)
  let L := Matrix.diagonal fun j => (a j:ℂ)
  have hE' : R*E=E*v := actOnSubspace_mul_embedding E hE V
  have he : Eᴴ*Rᴴ=(E*v)ᴴ := by rw [← hE',Matrix.conjTranspose_mul]
  have hr : R*(E*L*Eᴴ)*Rᴴ=(E*v)*L*(E*v)ᴴ := by
    calc
      _ = (R*E)*L*(Eᴴ*Rᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hE',he]
  have hQ' : R*Q*Rᴴ=Q := actOnSubspace_fixes_outliers E hE Q hQ hHerm V
  change (u*R)*(Q+E*L*Eᴴ)*(u*R)ᴴ = u*Q*uᴴ+((u*E)*v)*L*((u*E)*v)ᴴ
  rw [Matrix.conjTranspose_mul]
  have h₁ : (u*R)*(Q+E*L*Eᴴ)*(Rᴴ*uᴴ) =
      u*((R*Q*Rᴴ)+(R*(E*L*Eᴴ)*Rᴴ))*uᴴ := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  rw [h₁,hQ',hr,Matrix.mul_add,Matrix.add_mul]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem fullOrbit_tail_separability_bound (hconc : HaarOrbitConcentration J) {N : ℕ} (hN : 0<N)
    (E : Matrix (A×D) J ℂ) (hE : Eᴴ*E=1)
    (Q : DensityMatrix A D) (hQ : Q*E=0) (hHerm : Qᴴ=Q)
    (a : J→ℝ) {ε : ℝ} (hε : 0<ε) (ha : ∑ i,(a i)^2≤4/(N:ℝ))
    (hdev : ε≤∑ j,|a j-mean a|)
    (hbudget : smallNetBudget ε (Fintype.card A) (Fintype.card D) (Fintype.card J)≤1/2) :
    unitaryHaar (A×D) {U | sepDistance (fullOrbit (Q+tailSpectrum E a) U)=0} ≤
      ENNReal.ofReal (Real.exp (-(Fintype.card J:ℝ)*(N:ℝ)*ε^2/12288)) := by
  let S := {U : FullU A D | sepDistance (fullOrbit (Q+tailSpectrum E a) U)=0}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (continuous_sepDistance.comp (continuous_fullOrbit _)).measurable measurable_const
  let f : FullU A D→ℝ≥0∞ := S.indicator 1
  have hf : Measurable f := measurable_const.indicator hS
  change unitaryHaar (A×D) S≤_
  rw [← lintegral_indicator_one hS,← rightHaar_average E hE f hf]
  have hh (U : FullU A D) :
      (∫⁻ V,f (U*actOnSubspace E hE V) ∂unitaryHaar J)≤
        ENNReal.ofReal (Real.exp (-(Fintype.card J:ℝ)*(N:ℝ)*ε^2/12288)) := by
    let u := (U:DensityMatrix A D)
    have hu : uᴴ*u=1 := matU_gram U
    have hUQ : (fullOrbit Q U)*(u*E)=0 := by
      change u*Q*uᴴ*(u*E)=0
      rw [Matrix.mul_assoc (u*Q) uᴴ,← Matrix.mul_assoc uᴴ u E,hu,Matrix.one_mul,Matrix.mul_assoc,hQ,Matrix.mul_zero]
    have hEU : (u*E)ᴴ*(u*E)=1 := by
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc uᴴ u E,hu,Matrix.one_mul,hE]
    let S' := {V : MatU J | sepDistance (orbitState (u*E) (fullOrbit Q U) a V)=0}
    have hS' : MeasurableSet S' :=
      measurableSet_eq_fun (continuous_orbitDistance _ _ _).measurable measurable_const
    have hval (V : MatU J) : f (U*actOnSubspace E hE V)=S'.indicator 1 V := by
      have hmem : U*actOnSubspace E hE V∈S ↔ V∈S' := by
        change sepDistance (fullOrbit (Q+tailSpectrum E a) (U*actOnSubspace E hE V))=0 ↔
          sepDistance (orbitState _ _ _ V)=0
        rw [rotated_fullOrbit E hE Q hQ hHerm a U V]
      dsimp only [f]
      by_cases hV : V∈S'
      · rw [indicator_of_mem (hmem.mpr hV),indicator_of_mem hV]; rfl
      · rw [indicator_of_notMem (fun hh => hV (hmem.mp hh)),indicator_of_notMem hV]
    simp_rw [hval]
    rw [lintegral_indicator_one hS']
    exact nonflat_orbit_separability_bound hconc hN _ hEU _ hUQ a hε ha hdev hbudget
  exact (lintegral_mono hh).trans_eq (by rw [lintegral_const,measure_univ,mul_one])

#print axioms rotated_fullOrbit
#print axioms fullOrbit_tail_separability_bound
end
end SeparableVolume
