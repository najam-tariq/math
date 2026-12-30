import NT.QuantumInformation.BellInjection.MixedStateNormalization

open Finset Matrix
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def coordinateSlice (b : B) (a : A→ℂ) (x : A×B) : ℂ := if x.2=b then a x.1 else 0

lemma coordinateSlice_size (b : B) (a : A→ℂ) : euclideanSize (coordinateSlice b a)=euclideanSize a := by
  apply (sq_eq_sq₀ (euclideanSize_nonneg _) (euclideanSize_nonneg _)).mp
  rw [euclideanSize_sq,euclideanSize_sq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coordinateSlice,apply_ite (fun z : ℂ => ‖z‖),apply_ite (fun z : ℝ => z^2),norm_zero,
    zero_pow (by decide : 2≠0),Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma restrictSlice_size_le (b : B) (a : A×B→ℂ) :
    euclideanSize (fun x : A => a (x,b))≤euclideanSize a := by
  apply (sq_le_sq₀ (euclideanSize_nonneg _) (euclideanSize_nonneg _)).mp
  rw [euclideanSize_slices_sq]
  exact Finset.single_le_sum (fun b' _ => sq_nonneg (euclideanSize (fun x : A => a (x,b'))))
    (Finset.mem_univ b)

def compressSlice (b : B) (W : Matrix (A×B) (A×B) ℂ) : Matrix A A ℂ :=
  fun a a' => W (a,b) (a',b)

lemma compressSlice_mulVec (b : B) (W : Matrix (A×B) (A×B) ℂ) (a : A→ℂ) (i : A) :
    (compressSlice b W *ᵥ a) i=(W *ᵥ coordinateSlice b a) (i,b) := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  simp only [coordinateSlice,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,compressSlice]

lemma compressSlice_norm_le (b : B) (W : Matrix (A×B) (A×B) ℂ) :
    ‖compressSlice b W‖≤‖W‖ := by
  apply opNorm_le_of_size_mulVec _ (norm_nonneg _)
  intro a
  have he : compressSlice b W *ᵥ a = fun i => (W *ᵥ coordinateSlice b a) (i,b) :=
    funext (compressSlice_mulVec b W a)
  rw [he]
  exact (restrictSlice_size_le _ _).trans ((euclideanSize_mulVec W _).trans_eq
    (congrArg (fun z : ℝ => ‖W‖*z) (coordinateSlice_size b a)))

lemma trace_mul_blockDiagonal (W : Matrix (A×B) (A×B) ℂ) (M : B→Matrix A A ℂ) :
    Matrix.trace (W*Matrix.blockDiagonal M)=∑ b : B, Matrix.trace (compressSlice b W*M b) := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,compressSlice]

/-- For a block-diagonal state, compressing a dual trace test onto
any visible label cannot increase its operator norm. -/
theorem TraceBound.blockDiagonal (M : B→Matrix A A ℂ) (c : B→ℝ)
    (h : ∀ b,TraceBound (M b) (c b)) : TraceBound (Matrix.blockDiagonal M) (∑ b,c b) := by
  intro W hW
  rw [trace_mul_blockDiagonal]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ =>
    h b _ ((compressSlice_norm_le b W).trans hW))

variable (d : ℕ) [NeZero d]
variable {R O J U V : Type*}
variable [Fintype R] [DecidableEq R] [Fintype O] [Fintype J]
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

lemma retainedReferenceBlock_traceBound (m : ℕ) [NeZero m] (g t visible : ℝ)
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1) (e : U×V≃Hubs d) :
    TraceBound (retainedReferenceBlock d (J := J) m g t visible ψ e) 1 :=
  ((averagedReferenceBlock_traceBound d (J := J) m g t visible ψ hψ).reindex
    (keepReferenceMap d e)).traceOutRight

lemma uniformBathMass_norm_sum (m : ℕ) [NeZero m] :
    (∑ σ : BathBasis O m, ‖uniformBathMass O m‖)=1 := by
  unfold uniformBathMass
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,bathSite_card,
    norm_inv,norm_pow,Complex.norm_natCast,Nat.cast_pow,mul_inv_cancel₀]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by
    have h : m≠0 := NeZero.ne m
    omega))

/-- The actual evolved mixed cut retains unit trace-norm bound before
the complementary-purity estimate is applied. -/
theorem physicalObservedCut_traceBound (m : ℕ) [NeZero m] (g t : ℝ)
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1) (e : U×V≃Hubs d) :
    TraceBound (physicalObservedCut d (J := J) (O := O) m g t ψ e) 1 := by
  rw [physicalObservedCut_blocks,← uniformBathMass_norm_sum (O := O) m]
  exact TraceBound.blockDiagonal _ _ (fun σ => by
    simpa only [mul_one] using (retainedReferenceBlock_traceBound d (J := J) m g t (bathField σ) ψ hψ e).smul
      (uniformBathMass O m))

theorem physicalObservedCut_traceBound_no_reference (m : ℕ) [NeZero m] (g t : ℝ)
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1) (e : U×V≃Hubs d) :
    TraceBound (discardObservedReference (physicalObservedCut d (J := J) (O := O) m g t ψ e)) 1 := by
  rw [physicalObservedCut_blocks,discardObservedReference_blocks,← uniformBathMass_norm_sum (O := O) m]
  exact TraceBound.blockDiagonal _ _ (fun σ => by
    rw [traceOutLeft_smul]
    simpa only [mul_one] using ((retainedReferenceBlock_traceBound d (J := J) m g t (bathField σ) ψ hψ e).traceOutLeft).smul
        (uniformBathMass O m))

theorem physicalObservedCut_purity (m n k : ℕ) [NeZero m] [Nonempty U] [Nonempty V]
    (hdm : d=2*m) (hU : Fintype.card U=d^k) (hk : k≤2)
    {γ T t : ℝ} (hγ : 0≤γ) (hT : 0≤T) (ht₀ : T≤t) (ht₁ : t≤2*T)
    (hn : 0<n) (hsize : (4*γ*T)^2≤(n:ℝ)) {c : ℝ} (hhidden : c*(n:ℝ) ≤ (Fintype.card J:ℝ))
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1) (e : U×V≃Hubs d) :
    ‖squareTrace (physicalObservedCut d (O := O) (J := J) m (collectiveScale γ n) t ψ e)‖≤
      (1+(d:ℝ)^2*((d:ℝ)^4*dephasingEnvelope d γ T c))/(d:ℝ)^(Fintype.card O+k) := by
  have h := physicalObservedCut_opNorm d (O := O) (J := J) m n hdm
    hγ hT ht₀ ht₁ hn hsize hhidden ψ hψ e
  rw [hU,Nat.cast_pow] at h
  exact (purity_bound_from_traceBound _ (physicalObservedCut_traceBound d (O := O) (J := J)
    m (collectiveScale γ n) t ψ hψ e)).trans
      (h.trans (sourceOperatorBound d _ k (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne d))) hk (by unfold dephasingEnvelope; positivity)))

theorem physicalObservedCut_purity_no_reference (m n k : ℕ) [NeZero m] [Nonempty U] [Nonempty V]
    (hdm : d=2*m) (hU : Fintype.card U=d^k) (hk : k≤2)
    {γ T t : ℝ} (hγ : 0≤γ) (hT : 0≤T) (ht₀ : T≤t) (ht₁ : t≤2*T)
    (hn : 0<n) (hsize : (4*γ*T)^2≤(n:ℝ)) {c : ℝ} (hhidden : c*(n:ℝ) ≤ (Fintype.card J:ℝ))
    (ψ : R×Site d→ℂ) (hψ : euclideanSize ψ≤1) (e : U×V≃Hubs d) :
    ‖squareTrace (discardObservedReference (physicalObservedCut d (O := O) (J := J) m
      (collectiveScale γ n) t ψ e))‖≤
      (1+(d:ℝ)^2*((d:ℝ)^4*dephasingEnvelope d γ T c))/(d:ℝ)^(Fintype.card O+k) := by
  have h := physicalObservedCut_opNorm_no_reference d (O := O) (J := J) m n hdm
    hγ hT ht₀ ht₁ hn hsize hhidden ψ hψ e
  rw [hU,Nat.cast_pow] at h
  exact (purity_bound_from_traceBound _ (physicalObservedCut_traceBound_no_reference d (O := O) (J := J)
    m (collectiveScale γ n) t ψ hψ e)).trans
      (h.trans (sourceOperatorBound d _ k (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne d))) hk (by unfold dephasingEnvelope; positivity)))

#print axioms TraceBound.blockDiagonal
#print axioms physicalObservedCut_traceBound
#print axioms physicalObservedCut_purity
#print axioms physicalObservedCut_purity_no_reference

end
end FastScramblers
