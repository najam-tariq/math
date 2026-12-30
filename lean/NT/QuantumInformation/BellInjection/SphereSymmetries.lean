import NT.QuantumInformation.BellInjection.ComplexHaarInput

open MeasureTheory Metric Finset WithLp
open scoped Classical BigOperators
namespace FastScramblers
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def sphereMeasurableEquiv (u : E≃ₗᵢ[ℝ]E) : UnitSphere E ≃ᵐ UnitSphere E where
  toEquiv := sphereEquiv u
  measurable_toFun := sphereEquiv_measurable u
  measurable_invFun := (u.symm.continuous.measurable.comp measurable_subtype_coe).subtype_mk

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

abbrev ComplexEuclidean (X : Type*) [Fintype X] := EuclideanSpace ℂ X

theorem haar_integral_invariant (u : ComplexEuclidean X ≃ₗᵢ[ℂ] ComplexEuclidean X)
    (f : ComplexUnitSphere X→ℂ) :
    (∫ z,f (sphereEquiv (asRealIsometry X u) z) ∂complexHaarInput X) =
      ∫ z,f z ∂complexHaarInput X :=
  (complexHaarInput_unitary X u).integral_comp
    (sphereMeasurableEquiv (asRealIsometry X u)).measurableEmbedding f

def imaginaryMulIso : ℂ≃ₗᵢ[ℂ]ℂ where
  toFun z := Complex.I*z
  invFun z := -Complex.I*z
  left_inv z := by change -Complex.I*(Complex.I*z)=z; rw [←mul_assoc]; simp [←pow_two,Complex.I_sq]
  right_inv z := by change Complex.I*(-Complex.I*z)=z; rw [←mul_assoc]; simp [←pow_two,Complex.I_sq]
  map_add' x y := mul_add _ _ _
  map_smul' c z := by change Complex.I*(c*z)=c*(Complex.I*z); ring
  norm_map' z := by
    change ‖Complex.I*z‖=‖z‖
    rw [norm_mul,Complex.norm_I,one_mul]

/-- Multiplication by i on exactly one coordinate. -/
def onePhase (j : X) : ComplexEuclidean X≃ₗᵢ[ℂ]ComplexEuclidean X :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : X =>
    if i=j then imaginaryMulIso else LinearIsometryEquiv.refl ℂ ℂ)

lemma onePhase_coord (j i : X) (z : ComplexEuclidean X) :
    onePhase j z i=(if i=j then Complex.I else 1)*z i := by
  unfold onePhase
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  change ((if i=j then imaginaryMulIso else LinearIsometryEquiv.refl ℂ ℂ) (z i)) =
    (if i=j then Complex.I else 1)*z i
  by_cases h : i=j
  · rw [if_pos h,if_pos h]
    rfl
  · simp [h]

def coordinatePermutation (e : X≃X) : ComplexEuclidean X≃ₗᵢ[ℂ]ComplexEuclidean X :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm

lemma coordinatePermutation_coord (e : X≃X) (i : X) (z : ComplexEuclidean X) :
    coordinatePermutation e z i=z (e i) := by
  unfold coordinatePermutation
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

def mixCoefficient : ℂ := ((Real.sqrt 2)⁻¹:ℝ)

lemma mixCoefficient_square : mixCoefficient^2=(1/2:ℂ) := by
  unfold mixCoefficient
  rw [← Complex.ofReal_pow,inv_pow,Real.sq_sqrt (by norm_num)]
  norm_num

lemma mixCoefficient_norm_square : ‖mixCoefficient‖^2=(1/2:ℝ) := by
  unfold mixCoefficient
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

def mixCoordinates (i j : X) (a : X→ℂ) (k : X) : ℂ :=
  if k=i then mixCoefficient*(a i+a j) else
    if k=j then mixCoefficient*(a i-a j) else a k

lemma mixCoordinates_i (i j : X) (a : X→ℂ) :
    mixCoordinates i j a i=mixCoefficient*(a i+a j) := by simp [mixCoordinates]

lemma mixCoordinates_j {i j : X} (h : i≠j) (a : X→ℂ) :
    mixCoordinates i j a j=mixCoefficient*(a i-a j) := by simp [mixCoordinates,Ne.symm h]

lemma mixCoordinates_outside {i j k : X} (hi : k≠i) (hj : k≠j) (a : X→ℂ) :
    mixCoordinates i j a k=a k := by simp [mixCoordinates,hi,hj]

lemma mixCoordinates_involutive {i j : X} (h : i≠j) (a : X→ℂ) :
    mixCoordinates i j (mixCoordinates i j a)=a := by
  funext k
  by_cases hi : k=i
  · subst k
    rw [mixCoordinates_i,mixCoordinates_i,mixCoordinates_j h]
    calc
      _ = 2*mixCoefficient^2*a i := by ring
      _ = _ := by rw [mixCoefficient_square]; ring
  · by_cases hj : k=j
    · subst k
      rw [mixCoordinates_j h,mixCoordinates_i,mixCoordinates_j h]
      calc
        _ = 2*mixCoefficient^2*a j := by ring
        _ = _ := by rw [mixCoefficient_square]; ring
    · rw [mixCoordinates_outside hi hj,mixCoordinates_outside hi hj]

lemma mix_pair_sq (x y : ℂ) :
    ‖mixCoefficient*(x+y)‖^2+‖mixCoefficient*(x-y)‖^2=‖x‖^2+‖y‖^2 := by
  simp only [norm_mul,mul_pow,mixCoefficient_norm_square]
  change (1/2:ℝ)*‖x+y‖^2+(1/2:ℝ)*‖x-y‖^2=_
  have h := parallelogram_law_with_norm ℂ x y
  linarith only [h]

lemma sum_mix_sq {i j : X} (h : i≠j) (a : X→ℂ) :
    ∑ k,‖mixCoordinates i j a k‖^2=∑ k,‖a k‖^2 := by
  let S : Finset X := (Finset.univ.erase i).erase j
  have hdec (f : X→ℝ) : (∑ k,f k)=f i+f j+∑ k ∈ S,f k := by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i), ← Finset.add_sum_erase _ f
      (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩)]
    abel
  rw [hdec (fun k => ‖mixCoordinates i j a k‖^2),hdec (fun k => ‖a k‖^2),
    mixCoordinates_i,mixCoordinates_j h,mix_pair_sq]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  have hj := (Finset.mem_erase.mp hk).1
  rw [mixCoordinates_outside hi hj]

/-- The exact two-coordinate 45-degree isometry; it fixes all other
coordinates and is an involution. -/
def pairMix (i j : X) (h : i≠j) : ComplexEuclidean X≃ₗᵢ[ℂ]ComplexEuclidean X where
  toFun a := WithLp.toLp 2 (mixCoordinates i j (WithLp.ofLp a))
  invFun a := WithLp.toLp 2 (mixCoordinates i j (WithLp.ofLp a))
  left_inv a := by simp only [WithLp.ofLp_toLp,mixCoordinates_involutive h,WithLp.toLp_ofLp]
  right_inv a := by simp only [WithLp.ofLp_toLp,mixCoordinates_involutive h,WithLp.toLp_ofLp]
  map_add' a b := by
    ext k
    change mixCoordinates i j (fun l => a l+b l) k =
      mixCoordinates i j (WithLp.ofLp a) k+mixCoordinates i j (WithLp.ofLp b) k
    by_cases hi : k=i <;> by_cases hj : k=j <;> simp [mixCoordinates,hi,hj,h,Ne.symm h] <;> ring
  map_smul' c a := by
    ext k
    change mixCoordinates i j (fun l => c*a l) k =
      c*mixCoordinates i j (WithLp.ofLp a) k
    by_cases hi : k=i <;> by_cases hj : k=j <;> simp [mixCoordinates,hi,hj,h,Ne.symm h] <;> ring
  norm_map' a := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    exact sum_mix_sq h (WithLp.ofLp a)

lemma pairMix_coord (i j : X) (h : i≠j) (z : ComplexEuclidean X) (k : X) :
    pairMix i j h z k=mixCoordinates i j (WithLp.ofLp z) k := rfl

#print axioms haar_integral_invariant
#print axioms pairMix

end
end FastScramblers
