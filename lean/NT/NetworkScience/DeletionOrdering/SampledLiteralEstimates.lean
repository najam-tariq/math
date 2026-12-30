import NT.NetworkScience.DeletionOrdering.SampledLiteralRates
import NT.NetworkScience.DeletionOrdering.LiteralLikelihoodComparison

open Filter Finset
open scoped Topology Classical BigOperators
namespace Newman
noncomputable section
namespace Pairing

def sampledClassDistance {V : Type} [Fintype V] (τ : V→Type3) : ℝ :=
  ‖sampledClassFraction τ-vertex‖

def classVarianceConstant : ℝ := ∑ i,vertex i*(1-vertex i)

lemma sampledClassDeviation_bound {V : Type} [Fintype V] (hV : 0 < Fintype.card V)
    {δ : ℝ} (hδ : 0 < δ) :
    degreeSampleMean (fun τ : V→Type3 => if δ ≤ sampledClassDistance τ then 1 else 0) ≤ classVarianceConstant/((Fintype.card V:ℝ)*δ^2) := by
  let g (i : Type3) (τ : V→Type3) : ℝ := if δ≤|sampledClassFraction τ i-vertex i| then 1 else 0
  have h (τ : V→Type3) : (if δ ≤ sampledClassDistance τ then (1:ℝ) else 0)≤∑ i,g i τ := by
    have hnon (i : Type3) : 0 ≤ g i τ := by dsimp [g]; split_ifs <;> norm_num
    by_cases hh : δ ≤ sampledClassDistance τ
    · have hw : ∃ i,δ≤|sampledClassFraction τ i-vertex i| := by
        by_contra! hn
        exact hh.not_gt ((pi_norm_lt_iff hδ).mpr (fun i => by simpa only [Real.norm_eq_abs,Pi.sub_apply] using hn i))
      obtain ⟨i,hi⟩ := hw
      simpa only [if_pos hh,g,if_pos hi] using Finset.single_le_sum (f := fun i => g i τ)
        (fun j _ => hnon j) (Finset.mem_univ i)
    · simpa only [if_neg hh] using Finset.sum_nonneg (fun i _ => hnon i)
  have hcomp : degreeSampleMean (fun τ : V→Type3 =>
      if δ ≤ sampledClassDistance τ then 1 else 0)≤∑ i,degreeSampleMean (g i) := by
    unfold degreeSampleMean
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro τ _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h τ) (degreeSampleWeight_nonneg τ)
  calc
    _ ≤ _ := hcomp
    _ ≤ ∑ i,vertex i*(1-vertex i)/((Fintype.card V:ℝ)*δ^2) := Finset.sum_le_sum fun i _ =>
      sampledClassFraction_deviation hV i hδ
    _ = _ := by unfold classVarianceConstant; rw [Finset.sum_div]

lemma sampledAboveFraction_near {V : Type} [Fintype V] (τ : V→Type3) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i, |sampledClassFraction τ i-vertex i| ≤ δ) (i : Type3) :
    |(sampledAboveCount τ i:ℝ)/(Fintype.card V:ℝ)-above i| ≤ 2*δ := by
  fin_cases i
  · change |(sampledAboveCount τ 0:ℝ)/(Fintype.card V:ℝ)-above 0| ≤ 2*δ
    have he : above 0=vertex 1+vertex 2 := by norm_num [above,vertex,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    rw [sampledAboveCount_zero,Nat.cast_add,add_div,he]
    change |sampledClassFraction τ 1+sampledClassFraction τ 2-(vertex 1+vertex 2)| ≤ 2*δ
    have hk : sampledClassFraction τ 1+sampledClassFraction τ 2-(vertex 1+vertex 2)=
        (sampledClassFraction τ 1-vertex 1)+(sampledClassFraction τ 2-vertex 2) := by ring
    rw [hk]
    exact (abs_add_le _ _).trans ((add_le_add (h 1) (h 2)).trans_eq (by ring))
  · change |(sampledAboveCount τ 1:ℝ)/(Fintype.card V:ℝ)-above 1| ≤ 2*δ
    have he : above 1=vertex 2 := by norm_num [above,vertex,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    rw [sampledAboveCount_one,he]
    exact (h 2).trans (by linarith)
  · change |(sampledAboveCount τ 2:ℝ)/(Fintype.card V:ℝ)-above 2| ≤ 2*δ
    have he : above 2=0 := rfl
    rw [sampledAboveCount_two,Nat.cast_zero,zero_div,he,sub_zero,abs_zero]
    positivity

lemma integer_removal_fraction_error (N a b : ℕ) (hN : 0 < N) (hb : 0 < b) :
    |((a*N/b:ℕ):ℝ)/(N:ℝ)-(a:ℝ)/b| ≤ 1/(N:ℝ) := by
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have he : ⌊(N:ℝ)*((a:ℝ)/b)⌋₊=a*N/b := by
    rw [← mul_div_assoc,mul_comm (N:ℝ),← Nat.cast_mul,Nat.floor_div_natCast,Nat.floor_natCast]
  have hl := Nat.floor_le (show 0 ≤ (N:ℝ)*((a:ℝ)/b) by positivity)
  have hu := Nat.lt_floor_add_one ((N:ℝ)*((a:ℝ)/b))
  rw [he] at hl hu
  rw [div_sub' hN'.ne',abs_div,abs_of_nonneg hN'.le,div_le_div_iff_of_pos_right hN',abs_le]
  exact ⟨by linarith only [hu],by linarith only [hl]⟩

lemma literalUniform_rate_error {V : Type} [Fintype V] (hV : 0 < Fintype.card V)
    (a b : ℕ) (hab : a ≤ b) (hb : 0 < b) :
    |(literalUniformCut V (a*Fintype.card V/b)).eligibleRate-(1-(a:ℝ)/b)| ≤ 1/(Fintype.card V:ℝ) := by
  let N := Fintype.card V
  have hN : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr hV.ne'
  have hr : a*N/b ≤ N := Nat.div_le_of_le_mul (Nat.mul_le_mul_right N hab)
  change |((N-a*N/b:ℕ):ℝ)/(N:ℝ)-(1-(a:ℝ)/b)|≤_
  rw [Nat.cast_sub hr,sub_div,div_self hN,sub_sub_sub_cancel_left,abs_sub_comm]
  exact integer_removal_fraction_error N a b hV hb

/-- The exact active rate is Lipschitz at the source degree law, with
the actual finite sample determining the active class and the integer
removed count. -/
theorem literalTargeted_rate_error {V : Type} [Fintype V] (τ : V→Type3) (hV : 0 < Fintype.card V)
    (r : ℕ) (x : ℝ) (i : Type3) {δ : ℝ} (hδ : 0 < δ)
    (hCount : ∀ j, |sampledClassFraction τ j-vertex j| ≤ δ)
    (hR : |(r:ℝ)/(Fintype.card V:ℝ)-x| ≤ δ)
    (hI₀ : above i+3*δ < x) (hI₁ : x+4*δ < above i+vertex i) (hCi : δ ≤ vertex i/2) :
    literalTargetClass τ r=i ∧
    vertex i/2*(Fintype.card V:ℝ) ≤ (Fintype.card (literalTargetedCut τ r).Eligible:ℝ) ∧
    |(literalTargetedCut τ r).eligibleRate-((above i+vertex i-x)/vertex i)| ≤ 8*δ/vertex i := by
  let N : ℝ := Fintype.card V
  let b := (sampledAboveCount τ i:ℝ)/N
  let c := (sampledClassCount τ i:ℝ)/N
  let z := (r:ℝ)/N
  let a := above i
  let m := vertex i
  let q := (a+m-x)/m
  have hN : 0 < N := Nat.cast_pos.mpr hV
  have hm : 0 < m := vertex_pos i
  have hb : |b-a| ≤ 2*δ := sampledAboveFraction_near τ hδ.le hCount i
  have hc : |c-m| ≤ δ := hCount i
  have hz : |z-x| ≤ δ := hR
  have hcLow : m/2 ≤ c := by linarith only [(abs_le.mp hc).1,hCi]
  have hcPos : 0 < c := (half_pos hm).trans_le hcLow
  have hfit₀ : b < z := by linarith only [(abs_le.mp hb).2,(abs_le.mp hz).1,hI₀]
  have hfit₁ : z < b+c := by linarith only [(abs_le.mp hb).1,(abs_le.mp hc).1,(abs_le.mp hz).2,hI₁]
  have hNat₀ : sampledAboveCount τ i < r := by
    have h := (div_lt_div_iff_of_pos_right hN).mp hfit₀
    exact_mod_cast h
  have hNat₁ : r < sampledAboveCount τ i+sampledClassCount τ i := by
    have h : z < ((sampledAboveCount τ i+sampledClassCount τ i:ℕ):ℝ)/N := by
      rw [Nat.cast_add,add_div]
      exact hfit₁
    have hh := (div_lt_div_iff_of_pos_right hN).mp h
    exact_mod_cast hh
  have hi := literalTargetClass_of_strict τ i r hNat₀ hNat₁
  have hrates : (literalTargetedCut τ r).eligibleRate=(b+c-z)/c := by
    rw [literalTargetedCut,hi]
    unfold LiteralCut.eligibleRate
    change ((sampledClassCount τ i-(r-sampledAboveCount τ i):ℕ):ℝ)/(Fintype.card (SampledClass τ i):ℝ)=_
    rw [sampledClass_card,Nat.cast_sub (show r-sampledAboveCount τ i ≤ sampledClassCount τ i by omega),
      Nat.cast_sub hNat₀.le]
    dsimp [b,c,z]
    rw [← add_div,← sub_div,div_div_div_cancel_right₀ hN.ne']
    congr 1
    ring
  have hq₀ : 0 ≤ q := by
    apply div_nonneg (by linarith only [hI₁,hδ]) hm.le
  have hq₁ : q ≤ 1 := (div_le_one hm).mpr (by linarith only [hI₀,hδ])
  have hqeq : q*m=a+m-x := div_mul_cancel₀ _ hm.ne'
  have hErr : b+c-z-c*q = ((b-a)+(1-q)*(c-m))-(z-x) := by
    have h := hqeq
    linear_combination -h
  have hprod : |(1-q)*(c-m)| ≤ δ := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hq₁)]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ hq₀) (abs_nonneg _)).trans
      (by simpa only [one_mul] using hc)
  refine ⟨hi,?_,?_⟩
  · rw [literalTargetedCut,hi]
    change (vertex i/2)*N ≤ (Fintype.card (SampledClass τ i):ℝ)
    rw [sampledClass_card]
    exact (le_div_iff₀ hN).mp hcLow
  · rw [hrates,div_sub' hcPos.ne',hErr,abs_div,abs_of_nonneg hcPos.le]
    have ht := abs_sub_le ((b-a)+(1-q)*(c-m)) 0 (z-x)
    simp only [sub_zero,zero_sub,abs_neg] at ht
    have hs := abs_add_le (b-a) ((1-q)*(c-m))
    have hu : |(b-a)+(1-q)*(c-m)-(z-x)| ≤ 4*δ := by linarith only [ht,hs,hb,hprod,hz]
    exact (div_le_div_of_nonneg_right hu hcPos.le).trans
      (by simpa only [show 4*δ/(m/2)=8*δ/m by ring] using
        div_le_div_of_nonneg_left (show 0 ≤ 4*δ by positivity) (half_pos hm) hcLow)

#print axioms sampledClassDeviation_bound
#print axioms literalTargeted_rate_error

end Pairing
end
end Newman
