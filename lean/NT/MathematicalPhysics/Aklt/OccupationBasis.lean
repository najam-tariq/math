import NT.MathematicalPhysics.Aklt.FiniteTensorCoordinates
import NT.MathematicalPhysics.Aklt.CoherentSection

open Finset Complex MvPolynomial
open scoped BigOperators ComplexConjugate

namespace AKLT.FiniteTensor

open SpinCasimir ManySite

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Computational words with a given down count are indexed by
their sets of down positions, with the literal binomial count. -/
theorem wordFiber_card {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    (weightFiber (ι:=ι) k).card = (Fintype.card ι).choose k := by
  classical
  let f (w : Word ι) : Finset ι := univ.filter (fun i => w i=true)
  let g (s : Finset ι) : Word ι := fun i => decide (i∈s)
  have hfg (s : Finset ι) : f (g s)=s := by ext i; simp [f,g]
  have hgf (w : Word ι) : g (f w)=w := by
    funext i
    cases h : w i <;> simp [g,f,h]
  let E : (↥(weightFiber (ι:=ι) k)) ≃ ↥(powersetCard k (univ : Finset ι)) :=
    { toFun := fun w => ⟨f w.val,mem_powersetCard.mpr
        ⟨subset_univ _,(mem_weightFiber _ _).mp w.property⟩⟩
      invFun := fun s => ⟨g s.val,(mem_weightFiber _ _).mpr (by
        change (f (g s.val)).card=k
        rw [hfg]
        exact (mem_powersetCard.mp s.property).2)⟩
      left_inv := fun w => Subtype.ext (hgf w.val)
      right_inv := fun s => Subtype.ext (hfg s.val) }
  have he := Fintype.card_congr E
  rw [Fintype.card_coe,Fintype.card_coe,card_powersetCard,card_univ] at he
  exact he

abbrev Occupancy (V : Type*) (z : ℕ) := V → Fin (z+1)

/-- The coherent occupation index counts up slots. Raw true labels
are down slots, as in the Pauli representation. -/
def upKey {z : ℕ} (w : RawWord V z) : Occupancy V z :=
  fun v => ⟨z-occupation w v,by omega⟩

omit [Fintype V] [LinearOrder V] in
theorem upKey_eq_iff {z : ℕ} (u w : RawWord V z) :
    upKey u=upKey w ↔ occupation u=occupation w := by
  constructor
  · intro h
    funext v
    have hh := congrArg Fin.val (congrFun h v)
    change z-occupation u v=z-occupation w v at hh
    have h₁ := occupation_le u v
    have h₂ := occupation_le w v
    omega
  · intro h
    funext v
    apply Fin.ext
    exact congrArg (fun k => z-k) (congrFun h v)

def representative {z : ℕ} (a : Occupancy V z) : RawWord V z :=
  fun v i => decide (i.val < z-(a v).val)

omit [Fintype V] [LinearOrder V] in
theorem upKey_representative {z : ℕ} (a : Occupancy V z) :
    upKey (representative a)=a := by
  funext v
  apply Fin.ext
  change z-downCount (fun i : Fin z => decide (i.val < z-(a v).val))=(a v).val
  rw [downCount_threshold z _ (Nat.sub_le ..)]
  exact Nat.sub_sub_self (Nat.le_of_lt_succ (a v).isLt)

noncomputable def upBucket {z : ℕ} (a : Occupancy V z) : Finset (RawWord V z) := by
  classical
  exact univ.filter (fun w => upKey w=a)

theorem mem_upBucket {z : ℕ} (a : Occupancy V z) (w : RawWord V z) :
    w ∈ upBucket a ↔ upKey w=a := by
  classical
  simp [upBucket]

theorem upBucket_card {z : ℕ} (a : Occupancy V z) :
    (upBucket a).card = ∏ v, z.choose (a v).val := by
  classical
  let E : ↥(upBucket a) ≃ (∀ v : V, ↥(weightFiber (ι:=Fin z) (z-(a v).val))) :=
    { toFun := fun w v => ⟨w.val v,(mem_weightFiber _ _).mpr (by
        have h := congrArg Fin.val (congrFun ((mem_upBucket _ _).mp w.property) v)
        change z-occupation w.val v=(a v).val at h
        change occupation w.val v=z-(a v).val
        have h₁ := occupation_le w.val v
        have h₂ := (a v).isLt
        omega)⟩
      invFun := fun k => ⟨fun v => (k v).val,(mem_upBucket _ _).mpr (by
        funext v
        apply Fin.ext
        have h := (mem_weightFiber _ _).mp (k v).property
        change z-downCount (k v).val=(a v).val
        rw [h,Nat.sub_sub_self (Nat.le_of_lt_succ (a v).isLt)])⟩
      left_inv := fun w => Subtype.ext rfl
      right_inv := fun k => funext fun v => Subtype.ext rfl }
  have he := Fintype.card_congr E
  rw [Fintype.card_coe,Fintype.card_pi] at he
  simp only [Fintype.card_coe] at he
  rw [he]
  apply prod_congr rfl
  intro v _
  rw [wordFiber_card,Fintype.card_fin,Nat.choose_symm (Nat.le_of_lt_succ (a v).isLt)]

noncomputable def occupationScale {z : ℕ} (a : Occupancy V z) : ℝ :=
  Real.sqrt (upBucket a).card

noncomputable def occupationCoeff {z : ℕ} (ψ : State V z) (a : Occupancy V z) : ℂ :=
  (occupationScale a:ℂ)*ψ (representative a)

theorem occupationScale_prod {z : ℕ} (a : Occupancy V z) :
    occupationScale a = ∏ v, coherentScale z (a v) := by
  rw [occupationScale,upBucket_card]
  push_cast
  simp [coherentScale,Real.sqrt_prod]

theorem constant_on_upBucket {z : ℕ} (ψ : State V z) (hψ : LocalSymmetry ψ)
    (a : Occupancy V z) (w : RawWord V z) (hw : w∈upBucket a) :
    ψ w=ψ (representative a) :=
  (localSymmetry_iff_counts ψ).mp hψ _ _ ((upKey_eq_iff _ _).mp
    (((mem_upBucket _ _).mp hw).trans (upKey_representative a).symm))

/-- The normalized occupation coefficients preserve the Hilbert
norm of the raw locally symmetric tensor. -/
theorem occupationCoeff_norm {z : ℕ} (ψ : State V z) (hψ : LocalSymmetry ψ) :
    (∑ a : Occupancy V z, normSq (occupationCoeff ψ a)) = ∑ w, normSq (ψ w) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (s:=univ) (t:=(univ : Finset (Occupancy V z))) (g:=upKey)
    (fun _ _ => mem_univ _) (fun w => normSq (ψ w))]
  apply sum_congr rfl
  intro a _
  change _ = ∑ w∈upBucket a, normSq (ψ w)
  have he (w : RawWord V z) (hw : w∈upBucket a) :
      normSq (ψ w)=normSq (ψ (representative a)) := by
    rw [constant_on_upBucket ψ hψ a w hw]
  rw [sum_congr rfl he,sum_const,occupationCoeff,normSq_mul,normSq_ofReal,occupationScale,
    Real.mul_self_sqrt (Nat.cast_nonneg _),nsmul_eq_mul]

/-- Use the actual bra spinor, with the up coordinate put into the
second polynomial variable. This is forced by the word exponents
of the physical polynomial model. -/
def braArgument (x : Spinor) : Spinor := ⟨conj x.v,conj x.u⟩

theorem braArgument_mass (x : Spinor) : (braArgument x).mass=x.mass := by
  simp [braArgument,Spinor.mass,normSq_conj,add_comm]

theorem braArgument_bloch (x : Spinor) :
    (braArgument x).bloch = fun i => if i=2 then -x.bloch i else x.bloch i := by
  have h : conj (braArgument x).u*(braArgument x).v = conj x.u*x.v := by
    simp [braArgument,mul_comm]
  funext i
  fin_cases i
  · change 2*(conj (braArgument x).u*(braArgument x).v).re =
      (if (0:Fin 3)=2 then -x.bloch 0 else x.bloch 0)
    rw [h]
    rfl
  · change 2*(conj (braArgument x).u*(braArgument x).v).im =
      (if (1:Fin 3)=2 then -x.bloch 1 else x.bloch 1)
    rw [h]
    rfl
  · change normSq (braArgument x).u - normSq (braArgument x).v =
      (if (2:Fin 3)=2 then -x.bloch 2 else x.bloch 2)
    simp [braArgument,Spinor.bloch,normSq_conj]

/-- The polynomial contraction at the bra spinors is exactly the
ordinary coherent overlap in the normalized occupation basis. -/
theorem tensorForm_coherent_overlap {z : ℕ} (ψ : State V z) (hψ : LocalSymmetry ψ)
    (x : V → Spinor) :
    spinorEval (fun v => braArgument (x v)) (tensorForm z ψ) =
      ∑ a : Occupancy V z,
        occupationCoeff ψ a * ∏ v, conj (coherentAmplitude z (x v) (a v)) := by
  classical
  rw [tensorForm_eq_product]
  simp only [spinorEval,map_sum,map_mul,map_prod,map_pow,MvPolynomial.eval_C,
    MvPolynomial.eval_X,spinorValue,if_true,braArgument]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s:=univ) (t:=(univ : Finset (Occupancy V z))) (g:=upKey) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro a _
  let F (v : V) : ℂ := (conj (x v).u)^(a v).val * (conj (x v).v)^(z-(a v).val)
  have h (w : RawWord V z) (hw : w∈upBucket a) :
      ψ w *(∏ v, (conj (x v).v)^occupation w v*(conj (x v).u)^(z-occupation w v)) =
        ψ (representative a)*∏ v, F v := by
    rw [constant_on_upBucket ψ hψ a w hw]
    congr 1
    apply prod_congr rfl
    intro v _
    have hv := congrArg Fin.val (congrFun ((mem_upBucket a w).mp hw) v)
    change z-occupation w v=(a v).val at hv
    have hp : occupation w v=z-(a v).val := by
      have ho := occupation_le w v
      omega
    simp only [F,hp,Nat.sub_sub_self (Nat.le_of_lt_succ (a v).isLt),mul_comm]
  change (∑ w∈upBucket a, ψ w*(∏ v,
    (conj (x v).v)^occupation w v*(conj (x v).u)^(z-occupation w v))) = _
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul]
  have hprod : (∏ v, conj (coherentAmplitude z (x v) (a v))) =
      (occupationScale a:ℂ)*∏ v,F v := by
    rw [occupationScale_prod,Complex.ofReal_prod,← prod_mul_distrib]
    apply prod_congr rfl
    intro v _
    simp only [coherentAmplitude,map_mul,map_pow,Complex.conj_ofReal,F]
    ring
  rw [hprod,occupationCoeff]
  have hs : (occupationScale a:ℂ)*(occupationScale a:ℂ) = (upBucket a).card := by
    rw [←Complex.ofReal_mul,occupationScale,Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  rw [show (occupationScale a:ℂ)*ψ (representative a)*
      ((occupationScale a:ℂ)*∏ v,F v) =
      ((occupationScale a:ℂ)*(occupationScale a:ℂ))*(ψ (representative a)*∏ v,F v) by ring,hs]

#print axioms wordFiber_card
#print axioms upBucket_card
#print axioms occupationCoeff_norm
#print axioms tensorForm_coherent_overlap

end AKLT.FiniteTensor
