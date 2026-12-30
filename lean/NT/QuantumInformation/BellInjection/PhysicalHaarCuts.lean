import NT.QuantumInformation.BellInjection.HaarTraceDistance

open Finset Matrix MeasureTheory
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

-- The generic reservoir modules use Classical's decision procedure on
-- the spectator index. Match the same Fintype enumeration after taking a sum.
local instance (priority := high) {K L : Type*} : DecidableEq (K⊕L) :=
  fun a b => Classical.propDecidable (a=b)

variable (d : ℕ) [NeZero d]
variable {R O J U V : Type*}
variable [Fintype R] [DecidableEq R] [Fintype O] [Fintype J]
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

abbrev PhysicalCutIndex (R U O : Type*) (m : ℕ) := (R×U)×BathBasis O m
abbrev PhysicalComplementIndex (V J : Type*) (m : ℕ) := V×BathBasis J m

/-- The output basis split across a physical cut which keeps the reference,
with the actual spectator and hub coordinates on the two sides. -/
def physicalCutEquiv (m : ℕ) (e : U×V ≃ Hubs d) :
    PhysicalCutIndex R U O m × PhysicalComplementIndex V J m ≃
      ReferencedPhysical R d (O⊕J) m where
  toFun x := (x.1.1.1,(e (x.1.1.2,x.2.1),Sum.elim x.1.2 x.2.2))
  invFun a := (((a.1,(e.symm a.2.1).1),fun o => a.2.2 (Sum.inl o)),
    ((e.symm a.2.1).2,fun j => a.2.2 (Sum.inr j)))
  left_inv := by
    rintro ⟨⟨⟨r,u⟩,o⟩,⟨v,j⟩⟩
    simp only [Equiv.symm_apply_apply]
    rfl
  right_inv := by
    rintro ⟨r,⟨h,b⟩⟩
    have hb : Sum.elim (fun o => b (Sum.inl o)) (fun j => b (Sum.inr j)) = b :=
      funext fun x => by cases x <;> rfl
    simp only [hb]
    change (r,e (e.symm h),b) = (r,h,b)
    rw [Equiv.apply_symm_apply]

def physicalCutReservoirOutput (m : ℕ) [NeZero m] (g t : ℝ)
    (ψ : R×Site d→ℂ) (e : U×V ≃ Hubs d) :
    Matrix (PhysicalCutIndex R U O m × PhysicalComplementIndex V J m)
      (ReservoirBasis d (O⊕J) m) ℂ :=
  (pureReservoirOutput d (J := O⊕J) m g t ψ).submatrix
    (physicalCutEquiv d m e) id

lemma averageIsometryOutput_rowReindex {K L I : Type*} [Fintype I]
    (M : Matrix L I ℂ) (f : K → L) :
    averageIsometryOutput (M.submatrix f id) = (averageIsometryOutput M).submatrix f f := by
  ext a b
  simp only [averageIsometryOutput,Matrix.smul_apply,Matrix.submatrix_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,id_eq]

lemma average_physicalCut_entry (m : ℕ) [NeZero m] (g t : ℝ)
    (ψ : R×Site d→ℂ) (e : U×V ≃ Hubs d)
    (r s : R) (u u' : U) (v v' : V) (σ σ' : BathBasis O m) (τ τ' : BathBasis J m) :
    averageIsometryOutput (physicalCutReservoirOutput d m g t ψ e)
      (((r,u),σ),(v,τ)) (((s,u'),σ'),(v',τ')) =
      physicalMixedEvolution d m g t (referenceSlice d (outer ψ ψ) r s)
        (e (u,v),Sum.elim σ τ) (e (u',v'),Sum.elim σ' τ') := by
  rw [physicalCutReservoirOutput,averageIsometryOutput_rowReindex]
  change referenceSliceMatrix
      (averageIsometryOutput (pureReservoirOutput d (J := O⊕J) m g t ψ)) r s
        (e (u,v),Sum.elim σ τ) (e (u',v'),Sum.elim σ' τ') = _
  let x : PhysicalBasis d (O⊕J) m := (e (u,v),Sum.elim σ τ)
  let y : PhysicalBasis d (O⊕J) m := (e (u',v'),Sum.elim σ' τ')
  have ht := congrArg (fun M : Matrix (PhysicalBasis d (O⊕J) m) (PhysicalBasis d (O⊕J) m) ℂ =>
    M x y) (pureReservoirOutput_average_slice d (J := O⊕J) m g t ψ r s)
  exact ht

theorem physicalCut_average_traceOutRight (m : ℕ) [NeZero m] (g t : ℝ)
    (ψ : R×Site d→ℂ) (e : U×V ≃ Hubs d) :
    traceOutRight (averageIsometryOutput (physicalCutReservoirOutput d (O := O) (J := J) m g t ψ e)) =
      physicalObservedCut d (O := O) (J := J) m g t ψ e := by
  ext ⟨⟨r,u⟩,σ⟩ ⟨⟨s,u'⟩,σ'⟩
  unfold traceOutRight physicalObservedCut traceObservedDiscard observedReferenceState observedBathBlock
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro τ _
  exact average_physicalCut_entry d m g t ψ e r s u u' v v σ σ' τ τ

lemma sumElim_eq_iff {K L E : Type*} (a a' : K → E) (b b' : L → E) :
    Sum.elim a b = Sum.elim a' b' ↔ a=a' ∧ b=b' := by
  constructor
  · exact fun h => ⟨funext fun x => congrFun h (Sum.inl x),
      funext fun y => congrFun h (Sum.inr y)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Swapping the two labels of the spectator partition preserves
every entry of the mixed evolution under its coordinate relabeling. -/
lemma physicalMixedEvolution_swap_spectators (m : ℕ) (g t : ℝ)
    (N : Matrix (Site d) (Site d) ℂ) (x y : Hubs d)
    (σ σ' : BathBasis O m) (τ τ' : BathBasis J m) :
    physicalMixedEvolution d m g t N (x,Sum.elim σ τ) (y,Sum.elim σ' τ') =
      physicalMixedEvolution d m g t N (x,Sum.elim τ σ) (y,Sum.elim τ' σ') := by
  simp only [physicalMixedEvolution_blocks,Matrix.blockDiagonal_apply,sumElim_eq_iff,
    bathField_sum,uniformBathMass_sum]
  simp only [show (τ=τ' ∧ σ=σ') ↔ (σ=σ' ∧ τ=τ') from and_comm]
  rw [
    show bathField τ+bathField σ=bathField σ+bathField τ from add_comm _ _,
    show uniformBathMass J m*uniformBathMass O m =
      uniformBathMass O m*uniformBathMass J m from mul_comm _ _]

theorem physicalCut_average_traceOutLeft (m : ℕ) [NeZero m] (g t : ℝ)
    (ψ : R×Site d→ℂ) (e : U×V ≃ Hubs d) :
    traceOutLeft (averageIsometryOutput (physicalCutReservoirOutput d (O := O) (J := J) m g t ψ e)) =
      discardObservedReference (physicalObservedCut d (O := J) (J := O) m g t ψ
        ((Equiv.prodComm V U).trans e)) := by
  ext ⟨v,τ⟩ ⟨v',τ'⟩
  unfold traceOutLeft discardObservedReference physicalObservedCut traceObservedDiscard
    observedReferenceState observedBathBlock
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro σ _
  rw [average_physicalCut_entry]
  exact physicalMixedEvolution_swap_spectators d m g t _ _ _ σ σ τ τ'

lemma card_physicalCutIndex (m k : ℕ) (hdm : d=2*m)
    (hR : Fintype.card R=d) (hU : Fintype.card U=d^k) :
    Fintype.card (PhysicalCutIndex R U O m) = d^(Fintype.card O+k+1) := by
  have hB : Fintype.card (BathBasis O m)=d^(Fintype.card O) := by
    unfold BathBasis
    rw [Fintype.card_fun,bathSite_card,← hdm]
  change Fintype.card ((R×U)×BathBasis O m) = _
  rw [Fintype.card_prod,Fintype.card_prod,hR,hU,hB]
  rw [pow_succ,pow_add]
  ring

lemma rowReindex_gram {K L I : Type*} [Fintype K] [Fintype L]
    (M : Matrix L I ℂ) (f : K ≃ L) :
    (M.submatrix f id)ᴴ * M.submatrix f id = Mᴴ * M := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
  exact f.sum_comp (fun x => star (M x a)*M x b)

theorem physicalCutReservoirOutput_gram (m : ℕ) [NeZero m] (g t : ℝ)
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ=1) (e : U×V ≃ Hubs d) :
    (physicalCutReservoirOutput d (O := O) (J := J) m g t ψ e)ᴴ *
      physicalCutReservoirOutput d (O := O) (J := J) m g t ψ e = 1 := by
  rw [physicalCutReservoirOutput,rowReindex_gram]
  exact pureReservoirOutput_gram d (J := O⊕J) m g t ψ hψ

/-- Both inequalities of Eq. (3) at the largest strictly sub-half
physical cut, keeping the reference. The complement can hide two fewer
than half of the spectators, so use the quarter-fraction estimate. -/
theorem physicalHaar_largest_cut_expected_trace_distance (m n k l : ℕ) [NeZero m]
    [Nonempty U] [Nonempty V] (hdm : d=2*m) (hn : 8 ≤ n)
    (htotal : Fintype.card O+Fintype.card J=n) (hS : 2*(Fintype.card O+k)=n)
    (hH : k+l=2) (hR : Fintype.card R=d)
    (hU : Fintype.card U=d^k) (hV : Fintype.card V=d^l)
    {γ T t : ℝ} (hγ : 0≤γ) (hT : 0≤T) (ht₀ : T≤t) (ht₁ : t≤2*T)
    (hsize : (4*γ*T)^2≤(n:ℝ)) (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ=1)
    (e : U×V ≃ Hubs d) :
    let W := physicalCutReservoirOutput d (O := O) (J := J) m (collectiveScale γ n) t ψ e
    (∫ ξ,dualTraceNorm (haarCutDelta W ξ) ∂complexHaarInput (ReservoirBasis d (O⊕J) m))
        ≤ Real.sqrt ((d:ℝ)^(n/2+1)*(squareTrace (traceOutLeft (averageIsometryOutput W))).re) ∧
    Real.sqrt ((d:ℝ)^(n/2+1)*(squareTrace (traceOutLeft (averageIsometryOutput W))).re) ≤
      Real.sqrt ((1+(d:ℝ)^2*((d:ℝ)^4*dephasingEnvelope d γ T (1/4)))/(d:ℝ)) := by
  dsimp only
  let W := physicalCutReservoirOutput d (O := O) (J := J) m (collectiveScale γ n) t ψ e
  have hn₂ : Fintype.card O+k=n/2 := by omega
  have hO : n≤4*Fintype.card O := by omega
  have hcast : (n:ℝ)≤4*(Fintype.card O:ℝ) := by exact_mod_cast hO
  have hhidden : (1/4:ℝ)*(n:ℝ) ≤ (Fintype.card O:ℝ) := by linarith
  have hcomp : Fintype.card J+l = n+2-(Fintype.card O+k) := by omega
  have heven : Even n := ⟨Fintype.card O+k,by omega⟩
  have hlt : 2*(Fintype.card O+k)<n+2 := by omega
  have hd : 0<d := Nat.pos_of_ne_zero (NeZero.ne d)
  constructor
  · have h := complexHaar_expected_cut_trace_distance W
    rw [card_physicalCutIndex d (O := O) m k hdm hR hU,hn₂,Nat.cast_pow] at h
    exact h
  · have hp := physicalObservedCut_purity_no_reference d (O := J) (J := O) m n l
      hdm hV (show l≤2 by omega) hγ hT ht₀ ht₁ (show 0<n by omega)
      hsize hhidden ψ hψ.le ((Equiv.prodComm V U).trans e)
    let c : ℝ := 1+(d:ℝ)^2*((d:ℝ)^4*dephasingEnvelope d γ T (1/4))
    have hc : 0≤c := by unfold c dephasingEnvelope; positivity
    apply Real.sqrt_le_sqrt
    change (d:ℝ)^(n/2+1)*(squareTrace (traceOutLeft (averageIsometryOutput W))).re ≤ c/(d:ℝ)
    rw [physicalCut_average_traceOutLeft]
    calc
      _ ≤ (d:ℝ)^(n/2+1)*(c/(d:ℝ)^(Fintype.card J+l)) :=
        mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hp) (by positivity)
      _ = c*((d:ℝ)^(Fintype.card O+k+1)/(d:ℝ)^(n+2-(Fintype.card O+k))) := by
        rw [← hn₂,hcomp]
        ring
      _ ≤ c*(1/(d:ℝ)) :=
        mul_le_mul_of_nonneg_left (near_half_reference_ratio d n (Fintype.card O+k) hd heven hlt) hc
      _ = _ := by ring

#print axioms physicalCut_average_traceOutRight
#print axioms physicalCut_average_traceOutLeft
#print axioms physicalCutReservoirOutput_gram
#print axioms physicalHaar_largest_cut_expected_trace_distance

end
end FastScramblers
