import NT.QuantumInformation.BellFraction.BiasedBath

open Finset
open scoped BigOperators Classical
namespace FixedFractionBell
noncomputable section

/-- Isolated bath spin in a field: x=βh and b=−tanh(βh). -/
theorem weight_eq_boltzmann (x : ℝ) (z : Bool) :
    weight (-Real.tanh x) z=Real.exp (-x*spin z)/(Real.exp x+Real.exp (-x)) := by
  have h : Real.exp x+Real.exp (-x)≠0 := ne_of_gt (by positivity)
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq]
  cases z <;> simp only [weight,spin,Bool.false_eq_true,if_true,if_false,mul_neg,mul_one,neg_neg]
  all_goals (field_simp; ring)

section FiniteWeights
variable {X : Type*} [Fintype X]

/-- Reweight a finite probability by f. The L¹ error is bounded by
its normalized second moment minus one. -/
theorem weighted_l1_reweight_le (μ f : X→ℝ) (hμ : ∀ i,0≤μ i) (hμ₁ : (∑ i,μ i)=1)
    (hz : 0<∑ i,μ i*f i) :
    (∑ i,μ i*|f i/(∑ i,μ i*f i)-1|) ≤
      Real.sqrt ((∑ i,μ i*(f i)^2)/(∑ i,μ i*f i)^2-1) := by
  let Z := ∑ i,μ i*f i
  let g := fun i => f i/Z-1
  have hg : (∑ i,μ i*(f i/Z))=1 := by
    simp_rw [← mul_div_assoc,← Finset.sum_div]
    exact div_self hz.ne'
  have hsq : (∑ i,μ i*(g i)^2) = (∑ i,μ i*(f i)^2)/Z^2-1 := by
    have he (i : X) : μ i*(g i)^2 = μ i*((f i)^2)/Z^2-2*(μ i*(f i/Z))+μ i := by
      dsimp [g]
      field_simp [show Z≠0 from hz.ne']
      ring
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,hg,hμ₁]
    ring
  have hm : 0≤∑ i,μ i*(g i)^2 := Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (sq_nonneg _)
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
    (r:=fun i => μ i*|g i|) (f:=μ) (g:=fun i => μ i*(g i)^2)
    (fun i _ => hμ i) (fun i _ => mul_nonneg (hμ i) (sq_nonneg _)) (fun i _ => by
      rw [mul_pow,sq_abs]
      ring)
  rw [hμ₁,one_mul] at h
  have hh : (∑ i,μ i*|g i|)≤Real.sqrt (∑ i,μ i*(g i)^2) := by
    apply (sq_le_sq₀ (Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (abs_nonneg _))
      (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt hm]
  rw [hsq] at hh
  exact hh
end FiniteWeights

variable (I : Type*) [Fintype I] [DecidableEq I]

abbrev SpectralPoint (I : Type*) := (Bool×Bool) × ((I×Bool)→Bool)

def energy (u : Bool×Bool) : ℝ := spin u.1+2*spin u.2

lemma energy_sq_le (u : Bool×Bool) : energy u ^ 2≤9 := by
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [energy,spin]

def productReference (b : ℝ) (p : SpectralPoint I) : ℝ :=
  (∏ j,weight b (p.2 j))/4

def relativeBoltzmann (s : ℝ) (p : SpectralPoint I) : ℝ :=
  Real.exp (s*energy p.1*∑ j : I×Bool,spin j.2*spin (p.2 j))

def relativePartition (b s : ℝ) : ℝ :=
  ∑ p : SpectralPoint I,productReference I b p*relativeBoltzmann I s p

lemma productReference_nonneg {b : ℝ} (hb : |b|≤1) (p : SpectralPoint I) :
    0≤productReference I b p :=
  div_nonneg (Finset.prod_nonneg fun j _ => weight_nonneg hb (p.2 j)) (by norm_num)

lemma productReference_sum (b : ℝ) : (∑ p,productReference I b p)=1 := by
  have hh : (∑ z : ((I×Bool)→Bool),∏ j,weight b (z j))=1 := by
    rw [← Fintype.prod_sum (fun (_j : I×Bool) (z : Bool) => weight b z)]
    simp only [weight_sum,Finset.prod_const_one]
  rw [Fintype.sum_prod_type]
  have he (u : Bool×Bool) : (∑ z : (I×Bool)→Bool,productReference I b (u,z))=1/4 := by
    change (∑ z : (I×Bool)→Bool,(∏ j,weight b (z j))/4)=1/4
    rw [← Finset.sum_div,hh]
  simp_rw [he]
  norm_num [Fintype.card_prod]

lemma relativePartition_eq (b s : ℝ) :
    relativePartition I b s =
      (∑ u : Bool×Bool,bathMoment (J:=I×Bool) Prod.snd b (s*energy u))/4 := by
  unfold relativePartition
  rw [Fintype.sum_prod_type,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  rw [bathMoment,Finset.sum_div]
  refine Finset.sum_bij (fun z _ => z) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => h) (fun z _ => ⟨z,Finset.mem_univ _,rfl⟩) ?_
  intro z _
  unfold productReference relativeBoltzmann
  ring

/-- The exact product bath and the Bell eigenvalues bound the
relative normalizer and every exponential moment of the full spectrum. -/
theorem relativePartition_bounds {b : ℝ} (hb : |b|≤1) (s : ℝ) :
    1≤relativePartition I b s ∧
      relativePartition I b s≤Real.exp ((Fintype.card (I×Bool):ℝ)*9*s^2/2) := by
  rw [relativePartition_eq]
  constructor
  · apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    calc
      1*4 = ∑ _ : Bool×Bool,(1:ℝ) := by norm_num [Fintype.card_prod]
      _ ≤ _ := Finset.sum_le_sum fun u _ => (balancedMoment_bounds I hb (s*energy u)).1
  · apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    calc
      _ ≤ ∑ _ : Bool×Bool,Real.exp ((Fintype.card (I×Bool):ℝ)*9*s^2/2) := by
        apply Finset.sum_le_sum
        intro u _
        refine (balancedMoment_bounds I hb (s*energy u)).2.trans (Real.exp_le_exp.mpr ?_)
        have hc : 0≤(Fintype.card (I×Bool):ℝ)*s^2/2 := by positivity
        nlinarith only [mul_le_mul_of_nonneg_right (energy_sq_le u) hc]
      _ = _ := by norm_num [Fintype.card_prod]; ring

/-- The classical L¹ distance in the actual common spectral
coordinates between the full reweighted Gibbs law and the product
reference, at the exact source constant 18. -/
theorem thermalSpectralL1_bound {b : ℝ} (hb : |b|≤1) (β g : ℝ) :
    (∑ p : SpectralPoint I,productReference I b p*
      |relativeBoltzmann I (-β*g) p/relativePartition I b (-β*g)-1|) ≤
      Real.sqrt (Real.exp (18*(Fintype.card (I×Bool):ℝ)*β^2*g^2)-1) := by
  let s := -β*g
  let Z := relativePartition I b s
  let μ := productReference I b
  let f := relativeBoltzmann I s
  have hZ := (relativePartition_bounds I hb s).1
  have hZpos : 0<Z := zero_lt_one.trans_le hZ
  have hf : (∑ p,μ p*f p^2)=relativePartition I b (2*s) := by
    unfold relativePartition
    apply Finset.sum_congr rfl
    intro p _
    have hh : f p^2=relativeBoltzmann I (2*s) p := by
      unfold f relativeBoltzmann
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hh]
  have h₂ := (relativePartition_bounds I hb (2*s)).2
  have hd : 1≤Z^2 := one_le_pow₀ hZ
  have hh := weighted_l1_reweight_le μ f (productReference_nonneg I hb)
    (productReference_sum I b) hZpos
  refine hh.trans (Real.sqrt_le_sqrt ?_)
  change (∑ p,μ p*f p^2)/Z^2-1≤_
  rw [hf]
  apply sub_le_sub_right
  have hn : 0≤relativePartition I b (2*s) :=
    zero_le_one.trans (relativePartition_bounds I hb (2*s)).1
  refine (div_le_self hn hd).trans (h₂.trans_eq ?_)
  congr 1
  unfold s
  ring

#print axioms weight_eq_boltzmann
#print axioms weighted_l1_reweight_le
#print axioms thermalSpectralL1_bound
end
end FixedFractionBell
