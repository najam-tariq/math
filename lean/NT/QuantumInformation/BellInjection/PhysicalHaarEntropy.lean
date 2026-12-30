import NT.QuantumInformation.BellInjection.HaarEntropy
import NT.QuantumInformation.BellInjection.PhysicalHaarCuts

open Finset Matrix MeasureTheory
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
namespace FastScramblers
noncomputable section

-- Keep the spectator enumeration definitionally identical to the pure
-- injection and average in the generic reservoir files.
local instance (priority := high) {K L : Type*} : DecidableEq (K⊕L) :=
  fun a b => Classical.propDecidable (a=b)

variable (d : ℕ) [NeZero d]
variable {R O J U V : Type*}
variable [Fintype R] [DecidableEq R] [Fintype O] [Fintype J]
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

abbrev PhysicalCutNoRefIndex (U O : Type*) (m : ℕ) := U×BathBasis O m

/-- Move the reference to the complementary cut, leaving the reservoir
coordinates and the physical tensor factors unchanged. -/
def moveCutReference {K L : Type*} (m : ℕ) :
    PhysicalCutNoRefIndex U K m × PhysicalCutIndex R V L m ≃
      PhysicalCutIndex R U K m × PhysicalComplementIndex V L m where
  toFun x := (((x.2.1.1,x.1.1),x.1.2),(x.2.1.2,x.2.2))
  invFun y := ((y.1.1.2,y.1.2),((y.1.1.1,y.2.1),y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def physicalEntropyCutReservoirOutput (m : ℕ) [NeZero m] (g t : ℝ)
    (ψ : R×Site d→ℂ) (e : U×V ≃ Hubs d) :
    Matrix (PhysicalCutNoRefIndex U O m × PhysicalCutIndex R V J m)
      (ReservoirBasis d (O⊕J) m) ℂ :=
  (physicalCutReservoirOutput d (O := O) (J := J) m g t ψ e).submatrix
    (moveCutReference (R := R) (U := U) (V := V) m) id

theorem physicalEntropyCutReservoirOutput_gram (m : ℕ) [NeZero m] (g t : ℝ)
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ=1) (e : U×V ≃ Hubs d) :
    (physicalEntropyCutReservoirOutput d (O := O) (J := J) m g t ψ e)ᴴ *
      physicalEntropyCutReservoirOutput d (O := O) (J := J) m g t ψ e = 1 := by
  rw [physicalEntropyCutReservoirOutput,rowReindex_gram]
  exact physicalCutReservoirOutput_gram d (O := O) (J := J) m g t ψ hψ e

theorem physicalEntropyCut_average_traceOutRight (m : ℕ) [NeZero m] (g t : ℝ)
    (ψ : R×Site d→ℂ) (e : U×V ≃ Hubs d) :
    traceOutRight (averageIsometryOutput (physicalEntropyCutReservoirOutput d
      (O := O) (J := J) m g t ψ e)) =
      discardObservedReference (physicalObservedCut d (O := O) (J := J) m g t ψ e) := by
  rw [← physicalCut_average_traceOutRight]
  unfold physicalEntropyCutReservoirOutput
  rw [averageIsometryOutput_rowReindex]
  ext ⟨u,σ⟩ ⟨u',σ'⟩
  unfold traceOutRight discardObservedReference
  simp only [Fintype.sum_prod_type,Matrix.submatrix_apply,moveCutReference,Equiv.coe_fn_mk]

theorem physicalEntropyCut_average_traceOutLeft (m : ℕ) [NeZero m] (g t : ℝ)
    (ψ : R×Site d→ℂ) (e : U×V ≃ Hubs d) :
    traceOutLeft (averageIsometryOutput (physicalEntropyCutReservoirOutput d
      (O := O) (J := J) m g t ψ e)) = physicalObservedCut d (O := J) (J := O) m g t ψ
        ((Equiv.prodComm V U).trans e) := by
  unfold physicalEntropyCutReservoirOutput
  rw [averageIsometryOutput_rowReindex]
  ext ⟨⟨r,v⟩,τ⟩ ⟨⟨s,v'⟩,τ'⟩
  unfold traceOutLeft physicalObservedCut traceObservedDiscard observedReferenceState observedBathBlock
  simp only [Fintype.sum_prod_type,Matrix.submatrix_apply,moveCutReference,Equiv.coe_fn_mk]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro σ _
  rw [average_physicalCut_entry]
  exact physicalMixedEvolution_swap_spectators d m g t _ _ _ σ σ τ τ'

lemma card_physicalCutNoRefIndex (m k : ℕ) (hdm : d=2*m) (hU : Fintype.card U=d^k) :
    Fintype.card (PhysicalCutNoRefIndex U O m) = d^(Fintype.card O+k) := by
  have hB : Fintype.card (BathBasis O m)=d^(Fintype.card O) := by
    unfold BathBasis
    rw [Fintype.card_fun,bathSite_card,← hdm]
  change Fintype.card (U×BathBasis O m)=_
  rw [Fintype.card_prod,hU,hB,pow_add,mul_comm]

lemma real_purity_nonneg {I : Type*} [Fintype I] {M : Matrix I I ℂ} (hM : M.IsHermitian) :
    0≤(squareTrace M).re := by
  rw [squareTrace_eq_ofReal_hilbertSchmidtSq hM,Complex.ofReal_re]
  exact hilbertSchmidtSq_nonneg M

/-- The physical purity estimate preceding the entropy step in the
paper, taking the reference on the complementary side. -/
theorem physicalHaar_largest_cut_scaled_purity (m n k l : ℕ) [NeZero m]
    [Nonempty U] [Nonempty V] (hdm : d=2*m) (hn : 8 ≤ n)
    (htotal : Fintype.card O+Fintype.card J=n) (hS : 2*(Fintype.card O+k)=n)
    (hH : k+l=2) (hU : Fintype.card U=d^k) (hV : Fintype.card V=d^l)
    {γ T t : ℝ} (hγ : 0≤γ) (hT : 0≤T) (ht₀ : T≤t) (ht₁ : t≤2*T)
    (hsize : (4*γ*T)^2≤(n:ℝ)) (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ=1)
    (e : U×V ≃ Hubs d) :
    let W := physicalEntropyCutReservoirOutput d (O := O) (J := J) m (collectiveScale γ n) t ψ e
    (d:ℝ)^(Fintype.card O+k)*(∫ ξ,haarCutPurity W ξ ∂complexHaarInput (ReservoirBasis d (O⊕J) m)) ≤
      (1+(d:ℝ)^2*((d:ℝ)^4*dephasingEnvelope d γ T (1/4)))*(1+1/(d:ℝ)^2) := by
  dsimp only
  let W := physicalEntropyCutReservoirOutput d (O := O) (J := J) m (collectiveScale γ n) t ψ e
  let P := traceOutRight (averageIsometryOutput W)
  let Q := traceOutLeft (averageIsometryOutput W)
  let C : ℝ := 1+(d:ℝ)^2*((d:ℝ)^4*dephasingEnvelope d γ T (1/4))
  let S := Fintype.card O+k
  have hC : 0≤C := by unfold C dephasingEnvelope; positivity
  have hO : n≤4*Fintype.card O := by omega
  have hJ : n≤4*Fintype.card J := by omega
  have hcO : (n:ℝ)≤4*(Fintype.card O:ℝ) := by exact_mod_cast hO
  have hcJ : (n:ℝ)≤4*(Fintype.card J:ℝ) := by exact_mod_cast hJ
  have hcomp : Fintype.card J+l = n+2-S := by dsimp [S]; omega
  have heven : Even n := ⟨S,by dsimp [S]; omega⟩
  have hlt : 2*S<n+2 := by dsimp [S]; omega
  have hd : 0<d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hP : (squareTrace P).re ≤ C/(d:ℝ)^S := by
    unfold P W
    rw [physicalEntropyCut_average_traceOutRight]
    apply (Complex.re_le_norm _).trans
    exact physicalObservedCut_purity_no_reference d (O := O) (J := J) m n k hdm hU
      (by omega) hγ hT ht₀ ht₁ (by omega) hsize
        (show (1/4:ℝ)*(n:ℝ) ≤ (Fintype.card J:ℝ) by linarith) ψ hψ.le e
  have hQ : (squareTrace Q).re ≤ C/(d:ℝ)^(n+2-S) := by
    unfold Q W
    rw [physicalEntropyCut_average_traceOutLeft,← hcomp]
    apply (Complex.re_le_norm _).trans
    exact physicalObservedCut_purity d (O := J) (J := O) m n l hdm hV
      (by omega) hγ hT ht₀ ht₁ (by omega) hsize
        (show (1/4:ℝ)*(n:ℝ) ≤ (Fintype.card O:ℝ) by linarith) ψ hψ.le
          ((Equiv.prodComm V U).trans e)
  let D := Fintype.card (ReservoirBasis d (O⊕J) m)
  let a : ℝ := (D:ℝ)/(D+1:ℕ)
  have ha : a≤1 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos D))).mpr
    simpa only [one_mul] using (show (D:ℝ) ≤ ((D+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ D)
  have hPQ : 0 ≤ (squareTrace P).re+(squareTrace Q).re :=
    add_nonneg (real_purity_nonneg (traceOutRight_hermitian (averageIsometryOutput_hermitian W)))
      (real_purity_nonneg (traceOutLeft_hermitian (averageIsometryOutput_hermitian W)))
  have he := complexHaar_expected_real_cut_purity W
  change (∫ ξ,haarCutPurity W ξ ∂complexHaarInput (ReservoirBasis d (O⊕J) m)) =
    a*((squareTrace P).re+(squareTrace Q).re) at he
  change (d:ℝ)^S*(∫ ξ,haarCutPurity W ξ ∂complexHaarInput (ReservoirBasis d (O⊕J) m)) ≤ _
  rw [he]
  calc
    _ ≤ (d:ℝ)^S*((squareTrace P).re+(squareTrace Q).re) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hPQ
    _ ≤ (d:ℝ)^S*(C/(d:ℝ)^S+C/(d:ℝ)^(n+2-S)) :=
      mul_le_mul_of_nonneg_left (add_le_add hP hQ) (by positivity)
    _ = C*(1+(d:ℝ)^S/(d:ℝ)^(n+2-S)) := by
      have hpow : (d:ℝ)^S≠0 := pow_ne_zero _ hd'.ne'
      field_simp [hpow,pow_ne_zero _ hd'.ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_right (near_half_physical_ratio d n S hd heven hlt) 1) hC

/-- Expected absolute von Neumann entropy deficit for the largest
physical cut, with the reference traced as the paper specifies. -/
theorem physicalHaar_largest_cut_expected_entropyDeficit (m n k l : ℕ) [NeZero m]
    [Nonempty U] [Nonempty V] (hdm : d=2*m) (hn : 8 ≤ n)
    (htotal : Fintype.card O+Fintype.card J=n) (hS : 2*(Fintype.card O+k)=n)
    (hH : k+l=2) (hU : Fintype.card U=d^k) (hV : Fintype.card V=d^l)
    {γ T t : ℝ} (hγ : 0≤γ) (hT : 0≤T) (ht₀ : T≤t) (ht₁ : t≤2*T)
    (hsize : (4*γ*T)^2≤(n:ℝ)) (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ=1)
    (e : U×V ≃ Hubs d) :
    let W := physicalEntropyCutReservoirOutput d (O := O) (J := J) m (collectiveScale γ n) t ψ e
    (∫ ξ,(Fintype.card O+k:ℕ)*Real.log (d:ℝ)-vonNeumannEntropy (haarOutputCut W ξ)
      ∂complexHaarInput (ReservoirBasis d (O⊕J) m)) ≤
        Real.log ((1+(d:ℝ)^2*((d:ℝ)^4*dephasingEnvelope d γ T (1/4)))*(1+1/(d:ℝ)^2)) := by
  dsimp only
  let W := physicalEntropyCutReservoirOutput d (O := O) (J := J) m (collectiveScale γ n) t ψ e
  let μ := complexHaarInput (ReservoirBasis d (O⊕J) m)
  have hW := physicalEntropyCutReservoirOutput_gram d (O := O) (J := J) m (collectiveScale γ n) t ψ hψ e
  have h := complexHaar_expected_entropyDeficit W hW
  rw [card_physicalCutNoRefIndex d (O := O) m k hdm hU,Nat.cast_pow,Real.log_pow] at h
  apply h.trans
  apply Real.log_le_log _ (physicalHaar_largest_cut_scaled_purity d (O := O) (J := J) m n k l
    hdm hn htotal hS hH hU hV hγ hT ht₀ ht₁ hsize ψ hψ e)
  have hd : 0<(d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  apply mul_pos (pow_pos hd _)
  have hmono : (∫ _ : ComplexUnitSphere (ReservoirBasis d (O⊕J) m),
      1/(Fintype.card (PhysicalCutNoRefIndex U O m):ℝ) ∂μ) ≤ ∫ ξ,haarCutPurity W ξ ∂μ :=
    integral_mono (integrable_const _) (integrable_haar_real_continuous (continuous_haarCutPurity W))
      (fun ξ => density_purity_lower (haarOutputCut_posSemidef W ξ).isHermitian
        (haarOutputCut_trace_one W hW ξ))
  have hpos : 0 < ∫ _ : ComplexUnitSphere (ReservoirBasis d (O⊕J) m),
      1/(Fintype.card (PhysicalCutNoRefIndex U O m):ℝ) ∂μ := by
    have hs : (∫ _ : ComplexUnitSphere (ReservoirBasis d (O⊕J) m),
        1/(Fintype.card (PhysicalCutNoRefIndex U O m):ℝ) ∂μ) =
          1/(Fintype.card (PhysicalCutNoRefIndex U O m):ℝ) := by simp [μ]
    rw [hs]
    exact one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact hpos.trans_le hmono

#print axioms physicalEntropyCut_average_traceOutLeft
#print axioms physicalHaar_largest_cut_scaled_purity
#print axioms physicalHaar_largest_cut_expected_entropyDeficit

end
end FastScramblers
