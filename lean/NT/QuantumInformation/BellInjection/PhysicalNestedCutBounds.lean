import NT.QuantumInformation.BellInjection.ReservoirInitialAllCuts

open Finset Matrix
open scoped Classical BigOperators ComplexOrder Matrix
namespace FastScramblers
noncomputable section

lemma traceOutLeft_posSemidef {A B : Type*} [Fintype A]
    {P : Matrix (A×B) (A×B) ℂ} (hP : P.PosSemidef) : (traceOutLeft P).PosSemidef := by
  have h : traceOutLeft P = traceOutRight (P.submatrix (Equiv.prodComm B A) (Equiv.prodComm B A)) := rfl
  rw [h]
  -- The direct slice proof does not require B to have any inhabitants.
  have he : traceOutLeft P = ∑ a : A,P.submatrix (fun b => (a,b)) (fun b => (a,b)) := by
    ext i j
    simp only [traceOutLeft,Matrix.sum_apply,Matrix.submatrix_apply]
  rw [← h,he]
  exact Matrix.posSemidef_sum _ (fun a _ => hP.submatrix _)

lemma traceOutLeft_trace {A B : Type*} [Fintype A] [Fintype B] (P : Matrix (A×B) (A×B) ℂ) :
    (traceOutLeft P).trace=P.trace := by
  change (∑ b : B,∑ a : A,P (a,b) (a,b))=_
  unfold Matrix.trace
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (d : ℕ) [NeZero d]
variable {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]

lemma traceOutLeft_referenceSiteMarginal (S : Finset I)
    (M : Matrix (R×(I→Site d)) (R×(I→Site d)) ℂ) :
    traceOutLeft (referenceSiteMarginal S M)=siteMarginal S (traceOutLeft M) := by
  ext a a'
  change (∑ r : R,∑ c : CutSitesBasis (Site d) Sᶜ,
    M (r,siteCutEquiv S (Site d) (a,c)) (r,siteCutEquiv S (Site d) (a',c))) = _
  exact Finset.sum_comm

/-- Both uniform-cut bounds transfer to the truly nested smaller
physical site subset of a global density, with the reference kept
for trace distance and discarded for the entropy deficit. -/
theorem physical_nestedCut_inherits {S T : Finset I} (h : T⊆S)
    (M : Matrix (R×(I→Site d)) (R×(I→Site d)) ℂ) (hM : M.PosSemidef) (ht : M.trace=1)
    (σ : Matrix R R ℂ) {ε η : ℝ}
    (hε : dualTraceNorm (referenceSiteMarginal S M-withUniform (CutSitesBasis (Site d) S) σ)≤ε)
    (hη : (S.card:ℝ)*Real.log (d:ℝ)-vonNeumannEntropy (siteMarginal S (traceOutLeft M))≤η) :
    dualTraceNorm (referenceSiteMarginal T M-withUniform (CutSitesBasis (Site d) T) σ)≤ε ∧
    (T.card:ℝ)*Real.log (d:ℝ)-vonNeumannEntropy (siteMarginal T (traceOutLeft M))≤η := by
  let D := Site d
  let A := CutSitesBasis D T
  let B := CutSitesBasis D (S \ T)
  let P := siteMarginal S (traceOutLeft M)
  let Z := referenceSiteMarginal S M
  let e := nestedInside h D
  let er := nestedReferenceInside h R D
  have hP : P.PosSemidef := by
    unfold P siteMarginal
    exact traceOutRight_posSemidef ((traceOutLeft_posSemidef hM).submatrix _)
  have htP : P.trace=1 := by
    unfold P siteMarginal
    rw [traceOutRight_trace,trace_relabel_matrix,traceOutLeft_trace,ht]
  have hε' : dualTraceNorm (Z.submatrix er er-withUniform B (withUniform A σ))≤ε := by
    have hh := dualTraceNorm_relabel er (Z-withUniform (CutSitesBasis D S) σ)
    change dualTraceNorm (Z.submatrix er er-(withUniform (CutSitesBasis D S) σ).submatrix er er)=_ at hh
    have he : (withUniform (CutSitesBasis D S) σ).submatrix er er=withUniform B (withUniform A σ) := by
      calc
        _ = ((withUniform (CutSitesBasis D S) σ).submatrix ((Equiv.refl R).prodCongr e)
            ((Equiv.refl R).prodCongr e)).submatrix (Equiv.prodAssoc R A B) (Equiv.prodAssoc R A B) := rfl
        _ = _ := by rw [withUniform_relabel_right,withUniform_relabel_prod_assoc]
    rw [he] at hh
    exact hh.le.trans hε
  have hη' : Real.log (Fintype.card (A×B):ℝ)-vonNeumannEntropy (P.submatrix e e)≤η := by
    rw [Fintype.card_congr e,vonNeumannEntropy_relabel e hP.isHermitian,log_card_site_basis d S]
    exact hη
  have hh := smallerCut_inherits_bounds (P.submatrix e e) (hP.submatrix _)
    ((trace_relabel_matrix e P).trans htP) (Z.submatrix er er) σ hε' hη'
  rw [referenceSiteMarginal_nested h,siteMarginal_nested h,← log_card_site_basis d T]
  exact hh

#print axioms physical_nestedCut_inherits

end
end FastScramblers
