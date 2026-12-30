import NT.QuantumInformation.BellInjection.MixedCutOperator

open Finset Matrix
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

variable (d : ℕ) [NeZero d]
variable {R O J U V : Type*}
variable [Fintype R] [DecidableEq R] [Fintype O] [Fintype J]
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- The actual physical partial trace of the evolved mixed reservoir,
retaining the reference, hubs and visible spectator sites. -/
def observedReferenceState (m : ℕ) (g t : ℝ) (ψ : R×Site d→ℂ) :
    Matrix (RefHubs R d × BathBasis O m) (RefHubs R d × BathBasis O m) ℂ :=
  fun x y => observedBathBlock d (H := J) (physicalMixedEvolution d m g t
    (referenceSlice d (outer ψ ψ) x.1.1 y.1.1)) x.2 y.2 x.1.2 y.1.2

lemma observedReferenceState_blocks (m : ℕ) (g t : ℝ) (ψ : R×Site d→ℂ) :
    observedReferenceState d (O := O) (J := J) m g t ψ =
      Matrix.blockDiagonal (fun σ : BathBasis O m => uniformBathMass O m •
        averagedReferenceBlock d (J := J) m g t (bathField σ) ψ) := by
  ext x y
  unfold observedReferenceState
  rw [physical_hidden_trace,Matrix.blockDiagonal_apply]
  by_cases h : x.2=y.2 <;> simp [h,averagedReferenceBlock,Matrix.smul_apply]

/-- Discard coordinates L of the reference/hub block while retaining
every visible spectator and its off-diagonal indexing. -/
def traceObservedDiscard {K L W : Type*} [Fintype L] (e : K×L≃RefHubs R d)
    (M : Matrix (RefHubs R d×W) (RefHubs R d×W) ℂ) : Matrix (K×W) (K×W) ℂ :=
  fun x y => ∑ l : L,M ((e (x.1,l)),x.2) ((e (y.1,l)),y.2)

lemma traceObservedDiscard_blocks {K L W : Type*} [Fintype L] [DecidableEq W]
    (e : K×L≃RefHubs R d) (M : W→Matrix (RefHubs R d) (RefHubs R d) ℂ) :
    traceObservedDiscard d e (Matrix.blockDiagonal M)=
      Matrix.blockDiagonal (fun w => traceOutRight ((M w).submatrix e e)) := by
  ext x y
  by_cases h : x.2=y.2
  · simp [traceObservedDiscard,Matrix.blockDiagonal_apply,h,traceOutRight,Matrix.submatrix_apply]
  · simp [traceObservedDiscard,Matrix.blockDiagonal_apply,h]

def physicalObservedCut (m : ℕ) (g t : ℝ) (ψ : R×Site d→ℂ) (e : U×V≃Hubs d) :
    Matrix ((R×U)×BathBasis O m) ((R×U)×BathBasis O m) ℂ :=
  traceObservedDiscard d (keepReferenceMap d e) (observedReferenceState d (J := J) m g t ψ)

lemma physicalObservedCut_blocks (m : ℕ) (g t : ℝ) (ψ : R×Site d→ℂ) (e : U×V≃Hubs d) :
    physicalObservedCut d (O := O) (J := J) m g t ψ e=
      Matrix.blockDiagonal (fun σ : BathBasis O m => uniformBathMass O m •
        retainedReferenceBlock d (J := J) m g t (bathField σ) ψ e) := by
  unfold physicalObservedCut
  rw [observedReferenceState_blocks,traceObservedDiscard_blocks]
  congr 1
  funext σ
  unfold retainedReferenceBlock
  apply Matrix.ext
  intro a b
  simp only [traceOutRight,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]

def discardObservedReference {W : Type*} (M : Matrix ((R×U)×W) ((R×U)×W) ℂ) :
    Matrix (U×W) (U×W) ℂ :=
  fun x y => ∑ r : R,M ((r,x.1),x.2) ((r,y.1),y.2)

lemma discardObservedReference_blocks {W : Type*} [DecidableEq W] (M : W→Matrix (R×U) (R×U) ℂ) :
    discardObservedReference (Matrix.blockDiagonal M)=Matrix.blockDiagonal (fun w => traceOutLeft (M w)) := by
  ext x y
  by_cases h : x.2=y.2
  · simp [discardObservedReference,Matrix.blockDiagonal_apply,h,traceOutLeft]
  · simp [discardObservedReference,Matrix.blockDiagonal_apply,h]

lemma traceOutLeft_smul (c : ℂ) (M : Matrix (R×U) (R×U) ℂ) :
    traceOutLeft (c • M)=c • traceOutLeft M := by
  ext x y
  simp only [traceOutLeft,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]

lemma uniformBathMass_norm (m : ℕ) (hdm : d=2*m) :
    ‖uniformBathMass O m‖=1/(d:ℝ)^Fintype.card O := by
  unfold uniformBathMass
  rw [norm_inv,norm_pow,Complex.norm_natCast,← hdm,one_div]

/-- Eq. (1) of the repair, retaining the reference. The retained hub
alphabet U has size d raised to the number of retained hubs. The
visible spectator factors are the actual d-level sites. -/
theorem physicalObservedCut_opNorm (m n : ℕ) [NeZero m] [Nonempty U] [Nonempty V]
    (hdm : d=2*m) {γ T t : ℝ} (hγ : 0≤γ) (hT : 0≤T) (ht₀ : T≤t) (ht₁ : t≤2*T)
    (hn : 0<n) (hsize : (4*γ*T)^2≤(n:ℝ)) {c : ℝ} (hhidden : c*(n:ℝ) ≤ (Fintype.card J:ℝ))
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1) (e : U×V≃Hubs d) :
    ‖physicalObservedCut d (O := O) (J := J) m (collectiveScale γ n) t ψ e‖≤
      (1/(d:ℝ)^Fintype.card O)*
        (1/(Fintype.card U:ℝ)+(d:ℝ)^4*dephasingEnvelope d γ T c) := by
  rw [physicalObservedCut_blocks]
  apply opNorm_blockDiagonal_le _ (by unfold dephasingEnvelope; positivity)
  intro σ
  rw [norm_smul,uniformBathMass_norm d m hdm]
  exact mul_le_mul_of_nonneg_left
    (mixed_cut_opNorm_reference d (J := J) m n (visible := bathField σ) hγ hT ht₀ ht₁ hn hsize hhidden ψ hψ e)
    (by positivity)

/-- The same operator estimate after discarding the reference. -/
theorem physicalObservedCut_opNorm_no_reference (m n : ℕ) [NeZero m] [Nonempty U] [Nonempty V]
    (hdm : d=2*m) {γ T t : ℝ} (hγ : 0≤γ) (hT : 0≤T) (ht₀ : T≤t) (ht₁ : t≤2*T)
    (hn : 0<n) (hsize : (4*γ*T)^2≤(n:ℝ)) {c : ℝ} (hhidden : c*(n:ℝ) ≤ (Fintype.card J:ℝ))
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1) (e : U×V≃Hubs d) :
    ‖discardObservedReference (physicalObservedCut d (O := O) (J := J) m (collectiveScale γ n) t ψ e)‖≤
      (1/(d:ℝ)^Fintype.card O)*
        (1/(Fintype.card U:ℝ)+(d:ℝ)^4*dephasingEnvelope d γ T c) := by
  rw [physicalObservedCut_blocks,discardObservedReference_blocks]
  apply opNorm_blockDiagonal_le _ (by unfold dephasingEnvelope; positivity)
  intro σ
  rw [traceOutLeft_smul,norm_smul,uniformBathMass_norm d m hdm]
  exact mul_le_mul_of_nonneg_left
    (mixed_cut_opNorm_no_reference d (J := J) m n (visible := bathField σ) hγ hT ht₀ ht₁ hn hsize hhidden ψ hψ e)
    (by positivity)

lemma sourceOperatorBound (n k : ℕ) (hbase : 1≤d) (hk : k≤2) {η : ℝ} (hη : 0≤η) :
    (1/(d:ℝ)^n)*(1/(d:ℝ)^k+η)≤(1+(d:ℝ)^2*η)/(d:ℝ)^(n+k) := by
  have hd : 0<(d:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hbase)
  have hb : (1:ℝ)≤d := by exact_mod_cast hbase
  have hvol := pow_le_pow_right₀ hb hk
  rw [pow_add]
  have he : (1/(d:ℝ)^n)*(1/(d:ℝ)^k+η)=(1+(d:ℝ)^k*η)/((d:ℝ)^n*(d:ℝ)^k) := by
    field_simp [hd.ne']
    <;> ring
  rw [he]
  exact div_le_div_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_right hvol hη) _)
    (by positivity)

#print axioms observedReferenceState_blocks
#print axioms physicalObservedCut_opNorm
#print axioms physicalObservedCut_opNorm_no_reference
#print axioms sourceOperatorBound

end
end FastScramblers
