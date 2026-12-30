import NT.QuantumInformation.BellInjection.CommonInitialCutTests
import NT.QuantumInformation.BellInjection.CommonFinalVariances

open Finset Matrix MeasureTheory ProbabilityTheory Set Metric
open scoped Classical BigOperators NNReal ENNReal
namespace FastScramblers
noncomputable section

def scramblingMesh (n : ℕ) : ℝ≥0 := Real.toNNReal (((n:ℝ)^5)⁻¹)

lemma scramblingMesh_coe (n : ℕ) : (scramblingMesh n:ℝ)=((n:ℝ)^5)⁻¹ :=
  Real.coe_toNNReal _ (by positivity)

lemma scramblingMesh_pos {n : ℕ} (h : 0<n) : 0<scramblingMesh n := by
  have hn : 0<(n:ℝ) := Nat.cast_pos.mpr h
  rw [← NNReal.coe_pos,scramblingMesh_coe]
  positivity

lemma scrambling_grid_upper_test {x μ b δ : ℝ} (h : |x-μ|<δ) (hb : μ≤b) :
    x≤b+δ := by
  have hh := (le_abs_self (x-μ)).trans h.le
  linarith only [hh,hb]

variable (d : ℕ) [NeZero d] {n : ℕ}
variable {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]

set_option maxHeartbeats 2400000 in
/-- One actual pure Haar reservoir works on every initial largest cut
and every final largest cut, simultaneously for all normalized
referenced inputs and the entire time window. The numerical grid
budget is independently checked in both dimension regimes. -/
theorem exists_joint_scrambling_reservoir (m : ℕ) [NeZero m] (hdm : d=2*m) (hn : 8≤n)
    (heven : Even n) (hR : Fintype.card R=d) {γ T : ℝ} (hγ : 0≤γ) (hT : 0≤T)
    (hsize : (4*γ*T)^2≤(n:ℝ)) (hbudget : reservoirGridVarianceBudget n d T<1) :
    let g := collectiveScale γ n
    let δ := (1+|g| *(n:ℝ))*(scramblingMesh n:ℝ)
    ∃ ξ : ComplexUnitSphere (GlobalReservoirBasis d m n),
      (∀ S : ScramblingInitialLargestCut n,
        commonInitialTrace d S m hdm ξ≤Real.sqrt (1/(d:ℝ))+((n:ℝ)^2)⁻¹ ∧
        commonInitialEntropyDeficit d S m hdm ξ≤Real.log (1+1/(d:ℝ))+((n:ℝ)^2)⁻¹) ∧
      (∀ (S : ScramblingLargestCut n) (ψ : ComplexUnitSphere (R×Site d)) (t : ℝ),
        t∈Icc T (2*T) →
        commonFinalTrace d S m g t ψ ξ≤scramblingTraceBudget d γ T+((n:ℝ)^2)⁻¹+4*δ ∧
        commonFinalEntropyDeficit d S m g t ψ ξ≤scramblingEntropyBudget d γ T+((n:ℝ)^2)⁻¹+
          20*(1+(n/2:ℕ)*Real.log (d:ℝ))*δ) := by
  classical
  dsimp only
  let g := collectiveScale γ n
  let ε := scramblingMesh n
  let δ : ℝ := (1+|g| *(n:ℝ))*(ε:ℝ)
  let Ω := ComplexUnitSphere (GlobalReservoirBasis d m n)
  let μ := complexHaarInput (GlobalReservoirBasis d m n)
  have hnpos : 0<n := by omega
  have hε : 0<ε := scramblingMesh_pos hnpos
  obtain ⟨U,hU,hUc⟩ := exists_reference_site_net d hR hε
  obtain ⟨V,hVsub,hV,hVc⟩ := exists_scrambling_time_net hT hε
  letI : Nonempty ↥U := by
    have hs : (sphere (0 : EuclideanSpace ℂ (R×Site d)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨a,ha⟩ := hs
    obtain ⟨x,hx⟩ := hU ⟨a,ha⟩
    exact ⟨⟨x,hx.1⟩⟩
  letI : Nonempty ↥V := by
    obtain ⟨x,hx⟩ := hV T ⟨le_rfl,by linarith⟩
    exact ⟨⟨x,hx.1⟩⟩
  let I := ScramblingGridIndex n ↥U ↥V
  let f : I → Ω → ℝ := fun i =>
    match i.2 with
    | Sum.inl S => if i.1=0 then commonInitialTrace d S m hdm
                  else commonInitialEntropyDeficit d S m hdm
    | Sum.inr p => if i.1=0 then commonFinalTrace d p.1 m g p.2.2.1 p.2.1.1
                  else commonFinalEntropyDeficit d p.1 m g p.2.2.1 p.2.1.1
  have hmes : ∀ i,AEStronglyMeasurable (f i) μ := by
    rintro ⟨k,S|p⟩
    · by_cases hk : k=0
      · simpa only [f,hk,if_true] using (commonInitial_measurable d S m hdm).1.aestronglyMeasurable
      · simpa only [f,hk,if_false] using (commonInitial_measurable d S m hdm).2.aestronglyMeasurable
    · by_cases hk : k=0
      · simpa only [f,hk,if_true] using
          (commonFinalTrace_lipschitz d p.1 m g p.2.2.1 p.2.1.1).continuous.measurable.aestronglyMeasurable
      · have hm := (commonFinalEntropy_lipschitz d p.1 m g p.2.2.1 p.2.1.1).continuous.measurable
        simpa only [f,hk,if_false,commonFinalEntropyDeficit] using
          (measurable_const.sub hm :
            Measurable (fun ξ => (n/2:ℕ)*Real.log (d:ℝ)-commonFinalEntropy d p.1 m g p.2.2.1 p.2.1.1 ξ))
            |>.aestronglyMeasurable
  have hvars : ∀ i,evariance (f i) μ≤ENNReal.ofReal (reservoirVarianceCap d n) := by
    rintro ⟨k,S|p⟩
    · by_cases hk : k=0
      · simpa only [f,hk,if_true] using (commonInitial_variances d S m hdm).1
      · simpa only [f,hk,if_false] using (commonInitial_variances d S m hdm).2
    · by_cases hk : k=0
      · simpa only [f,hk,if_true] using commonFinalTrace_variance d p.1 m hdm g p.2.2.1 p.2.1.1
      · simpa only [f,hk,if_false] using commonFinalEntropyDeficit_variance d p.1 m hdm g p.2.2.1 p.2.1.1
  have hcard : (Fintype.card I:ℝ)≤
      4*2^(n+2)*(1+2*(n:ℝ)^5)^(2*d^2)*(1+T*(n:ℝ)^5) := by
    have hc : (Fintype.card I:ℝ)≤4*2^(n+2)*(U.card:ℝ)*(V.card:ℝ) := by
      have h := Nat.cast_le (α := ℝ).mpr (scrambling_grid_card_le n ↥U ↥V)
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Fintype.card_coe] using h
    refine hc.trans ?_
    have hU' : (U.card:ℝ)≤(1+2*(n:ℝ)^5)^(2*d^2) := by
      rwa [show (ε:ℝ)=((n:ℝ)^5)⁻¹ from scramblingMesh_coe n,div_inv_eq_mul] at hUc
    have hV' : (V.card:ℝ)≤1+T*(n:ℝ)^5 := by
      rwa [show (ε:ℝ)=((n:ℝ)^5)⁻¹ from scramblingMesh_coe n,div_inv_eq_mul] at hVc
    exact mul_le_mul (mul_le_mul_of_nonneg_left hU' (by positivity)) hV' (by positivity) (by positivity)
  obtain ⟨ξ,hξ⟩ := exists_reservoir_of_grid_budget μ f n d T hnpos (Nat.pos_of_ne_zero (NeZero.ne d)) hT
    hmes hcard hvars hbudget
  refine ⟨ξ,?_,?_⟩
  · intro S
    have hh := commonInitial_means d S m hdm
    have h₀ := hξ ((0:Fin 2),Sum.inl S)
    have h₁ := hξ ((1:Fin 2),Sum.inl S)
    simp only [f,if_true] at h₀
    simp only [f,show (1:Fin 2)≠0 by decide,if_false] at h₁
    exact ⟨scrambling_grid_upper_test h₀ hh.1,scrambling_grid_upper_test h₁ hh.2⟩
  · intro S ψ t ht
    obtain ⟨p,hp,hψ⟩ := hU ψ
    obtain ⟨s,hs,hts⟩ := hV t ht
    have hstime := hVsub hs
    have hnear : dist ψ p+|g| *(n:ℝ)*|t-s|≤δ := by
      rw [Real.dist_eq] at hts
      have h := add_le_add hψ (mul_le_mul_of_nonneg_left hts (by positivity : 0≤ |g| *(n:ℝ)))
      exact h.trans_eq (by unfold δ; ring)
    have hL : 0≤20*(1+(n/2:ℕ)*Real.log (d:ℝ)) := by
      have hd : (1:ℝ)≤d := by exact_mod_cast (show 1≤d from Nat.pos_of_ne_zero (NeZero.ne d))
      have hlog := Real.log_nonneg hd
      positivity
    have hpTrace := (le_abs_self _).trans ((commonFinalTrace_parameter_bound d S m g t s ψ p ξ).trans
      (mul_le_mul_of_nonneg_left hnear (by norm_num)))
    have hpEntropy := (le_abs_self _).trans
      ((commonFinalEntropyDeficit_parameter_bound d S m hdm g t s ψ p ξ).trans
        (mul_le_mul_of_nonneg_left hnear hL))
    have htTrace := commonFinalTrace_mean d S m hdm hn heven hR hγ hT hstime.1 hstime.2 hsize p
    have htEntropy := commonFinalEntropyDeficit_mean d S m hdm hn heven hγ hT hstime.1 hstime.2 hsize p
    let j : ScramblingLargestCut n×↥U×↥V := (S,⟨p,hp⟩,⟨s,hs⟩)
    have h₀ := hξ ((0:Fin 2),Sum.inr j)
    have h₁ := hξ ((1:Fin 2),Sum.inr j)
    simp only [f,j,if_true] at h₀
    simp only [f,j,show (1:Fin 2)≠0 by decide,if_false] at h₁
    have hb₀ := scrambling_grid_upper_test h₀ htTrace
    have hb₁ := scrambling_grid_upper_test h₁ htEntropy
    constructor
    · change _ ≤ _+4*δ
      linarith only [hpTrace,hb₀]
    · change _ ≤ _+20*(1+(n/2:ℕ)*Real.log (d:ℝ))*δ
      linarith only [hpEntropy,hb₁]

#print axioms exists_joint_scrambling_reservoir

end
end FastScramblers
