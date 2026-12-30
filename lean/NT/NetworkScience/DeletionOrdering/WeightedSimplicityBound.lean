import NT.NetworkScience.DeletionOrdering.MatchingRepairCounts
import NT.NetworkScience.DeletionOrdering.ConditionalSimplicity

open Finset Filter
open scoped Classical BigOperators Topology
namespace Newman
noncomputable section
namespace Match

variable {A V : Type*} [Fintype A] [Fintype V]

def defectBoundConstant (D : ℕ) (l u : ℝ) : ℝ :=
  (D:ℝ)*(2*(u/l)^4)+(D:ℝ)^2*(2*(u/l)^4)^2

def repairRatioConstant (D : ℕ) (l u : ℝ) : ℝ :=
  2*(u/l)^4*((D+1)*D:ℕ)

def simpleMassConstant (D J : ℕ) (l u : ℝ) : ℝ :=
  1/(2*(1+repairRatioConstant D l u)^J)

lemma repairRatioConstant_nonneg (D : ℕ) (l u : ℝ) :
    0≤repairRatioConstant D l u := by unfold repairRatioConstant; positivity

lemma simpleMassConstant_pos (D J : ℕ) (l u : ℝ) : 0<simpleMassConstant D J l u := by
  have h := repairRatioConstant_nonneg D l u
  unfold simpleMassConstant
  positivity

lemma lowLevels_half (w : Bare A→ℝ) (hw : ∀ p,0≤w p) (d : Bare A→ℕ) (J : ℕ)
    {C : ℝ} (hC : 2*C≤J)
    (hm : (∑ p, (d p:ℝ)*w p)≤C*(∑ p,w p)) :
    (∑ p,w p)/2≤∑ p ∈ lowLevels d J,w p := by
  let W := ∑ p,w p
  let W₀ := ∑ p ∈ lowLevels d J, w p
  let M := ∑ p, (d p:ℝ)*w p
  have hJ : 0<(J:ℝ)+1 := by positivity
  have hW : 0≤W := Finset.sum_nonneg fun p _ => hw p
  have hmask : W≤W₀+M/((J:ℝ)+1) := by
    dsimp only [W,W₀,M,lowLevels]
    rw [Finset.sum_filter,Finset.sum_div,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    by_cases h : d p≤J
    · rw [if_pos h]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw p)) hJ.le)
    · rw [if_neg h,zero_add,le_div_iff₀ hJ]
      have hp' : J+1≤d p := by omega
      have hp : (J:ℝ)+1≤(d p:ℝ) := by exact_mod_cast hp'
      simpa only [mul_comm (w p)] using mul_le_mul_of_nonneg_right hp (hw p)
  have hhalf : M/((J:ℝ)+1)≤W/2 := by
    rw [div_le_iff₀ hJ]
    calc
      M ≤ C*W := hm
      _ ≤ (((J:ℝ)+1)/2)*W := mul_le_mul_of_nonneg_right (by linarith) hW
      _ = _ := by ring
  change W/2≤W₀
  linarith

/-- For bounded ownership degrees, an everywhere positive and bounded
matching kernel gives simplicity probability bounded below uniformly
for every sufficiently large stub population. No table or local limit
assumption is needed. -/
theorem weighted_simplicity_mass_bound (owner : A→V) (K : A→A→ℝ) {l u : ℝ}
    (hl : 0<l) (hlu : l≤u) (hK : ∀ a b,l≤K a b ∧ K a b≤u)
    {D J : ℕ} (hD : ∀ v,(ownerStubs owner v).card≤D)
    (hJ : 2*defectBoundConstant D l u≤J)
    (hN : 6≤Fintype.card A) (hsize : 2*(J+4*(D+1)*D)≤Fintype.card A) :
    simpleMassConstant D J l u*totalKernelWeight K≤
      restrictedWeight K (OneType.IsSimpleMatching owner) := by
  let d := defectCount owner
  let w := kernelWeight K
  let W := ∑ p,w p
  let W₀ := ∑ p ∈ level d 0, w p
  let T := repairRatioConstant D l u
  have hw (p : Bare A) : 0≤w p :=
    (kernelWeight_pos K (fun a b => hl.trans_le (hK a b).1) p).le
  have hT : 0≤T := repairRatioConstant_nonneg D l u
  have hP : 0<(1+T)^J := by positivity
  have hW : totalKernelWeight K=W := by simp [totalKernelWeight,restrictedWeight,matchingSet,W,w]
  have hW₀ : restrictedWeight K (OneType.IsSimpleMatching owner)=W₀ := by
    unfold restrictedWeight W₀
    congr 1
    ext p
    simp only [mem_matchingSet,mem_level]
    exact (defectCount_zero_iff owner p).symm
  have hpop : 0<Fintype.card A := by omega
  let fallback : A := Classical.choice (Fintype.card_pos_iff.mp hpop)
  have hh := lowLevels_half w hw d J hJ (by
    simpa only [hW,defectBoundConstant] using defectWeight_le owner K hl hlu hK hN hD)
  have hh' := lowLevels_weight_le w d hT J
    (fun k hk => repair_kernel_level owner K hl hlu hK hD fallback (by omega) hsize k hk)
  have hh'' := hh.trans hh'
  rw [hW,hW₀]
  change (1/(2*(1+T)^J))*W≤W₀
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (show 0<2*(1+T)^J by positivity)]
  linarith only [show W/2≤(1+T)^J*W₀ from hh'',
    show W₀*(2*(1+T)^J)=2*((1+T)^J*W₀) from by ring]

#print axioms weighted_simplicity_mass_bound

end Match

namespace Pairing

open Match

lemma endpointTable_bounds (plus : Bool) (i j : Type3) :
    (1/100:ℝ)^2≤endpointTable plus i j ∧ endpointTable plus i j≤1 := by
  cases plus <;> fin_cases i <;> fin_cases j <;>
    norm_num [endpointTable,disassortative,assortative,minusNumerator,plusNumerator]

lemma endpointKernel_bounds (plus : Bool) (i j : Type3) :
    (1/100:ℝ)≤Real.sqrt (endpointTable plus i j) ∧ Real.sqrt (endpointTable plus i j)≤1 := by
  obtain ⟨h₁,h₂⟩ := endpointTable_bounds plus i j
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0:ℝ)≤1/100)]
    exact Real.sqrt_le_sqrt h₁
  · simpa using Real.sqrt_le_sqrt h₂

/-- The strictly positive, size-independent simplicity bound for the
actual Eq. (29) weighted matching law, at both archived endpoints. -/
theorem eventual_simplicityProbability_lb (plus : Bool) :
    ∃ c>0, ∀ᶠ n : ℕ in atTop, c ≤ simplicityProbability plus (n+1) := by
  obtain ⟨J,hJ⟩ := exists_nat_ge (2*defectBoundConstant 5 (1/100) 1)
  let c := simpleMassConstant 5 J (1/100) 1
  refine ⟨c,simpleMassConstant_pos _ _ _ _,?_⟩
  have hlarge : ∀ᶠ n : ℕ in atTop, 2*(J+4*(5+1)*5)≤n :=
    eventually_ge_atTop _
  filter_upwards [hlarge] with n hn
  let K (a b : Stub (n+1)) := Real.sqrt (endpointTable plus (stubColor a) (stubColor b))
  have hL : jointLaw (endpointTable plus) := by
    cases plus <;> first | exact disassortative_law | exact assortative_law
  have hw (p : Bare (Stub (n+1))) : kernelWeight K p=edgeWeight stubColor (endpointTable plus) p :=
    (edgeWeight_eq_stubProduct stubColor _ hL.1 (fun i j => (hL.2.1 i j).le) p).symm
  have hD (v : Vertex (n+1)) : (ownerStubs owner v).card≤5 := by
    have he : ownerStubs owner v=owned v := by ext a; simp [ownerStubs,owned]
    rw [he,owned_card]
    exact degree_bound v.1
  have hs : Fintype.card (Stub (n+1))=300000*(n+1) := stub_population_card _
  have hmass := weighted_simplicity_mass_bound owner K (l := 1/100) (u := 1)
    (by norm_num) (by norm_num) (fun a b => endpointKernel_bounds plus (stubColor a) (stubColor b))
    hD hJ (by omega) (by omega)
  unfold simplicityProbability
  apply (le_div_iff₀ (allMatchingWeight_pos plus (n+1))).mpr
  simpa [totalKernelWeight,restrictedWeight,matchingSet,allMatchingWeight,simpleMatchingWeight,simpleMatchings,hw,c] using hmass

theorem simple_fixed_phase_reversal (plus : Bool) :
    (∀ ε>0, Tendsto (fun n : ℕ => (negativeDesign plus n).simpleTest plus (giantIndicator ε)) atTop (𝓝 0)) ∧
    (∃ ε>0, Tendsto (fun n : ℕ => (positiveDesign plus n).simpleTest plus (noGiantIndicator ε)) atTop (𝓝 0)) := by
  obtain ⟨c,hc,hs⟩ := eventual_simplicityProbability_lb plus
  exact simple_fixed_phase_of_mass plus hc hs

#print axioms eventual_simplicityProbability_lb
#print axioms simple_fixed_phase_reversal

end Pairing
end
end Newman
