import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdMovingArcs

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

def fourthSelfHorizon (b : ℝ) (M : ℕ) : ℕ := (thirdSelfHorizon b M)^2

def fourthCellConstant (L : ℕ) : ℝ :=
  min (min (thirdCellConstant L/32) (thirdCellConstant L*initialVelocityMargin/16384))
    (min (1/8) (1/(4*Real.pi)))

def fourthSelfCellRadius (b : ℝ) (M L : ℕ) : ℝ :=
  min (thirdMixedCellRadius b M L/16)
    (thirdMixedCellRadius b M L*initialVelocityMargin/(8192*(fourthSelfHorizon b M:ℝ)))

theorem fourthCellConstant_pos {L : ℕ} (hL : 0 < L) : 0 < fourthCellConstant L := by
  have h := thirdCellConstant_pos hL
  have hη := initialVelocityMargin_pos
  unfold fourthCellConstant
  exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by norm_num) (by positivity))

private theorem nextHorizon_pos (b : ℝ) (hb : 24 ≤ b) (M : ℕ) :
    0 < firstNextReturnHorizon b M :=
  (pow_pos (by decide : (0:ℕ)<4) _).trans_le (firstNextReturnHorizon_bounds b hb M).1

/-- The explicit third mixed cell has a polynomial lower bound.
The minimum includes the true earlier mixed-gap radii. -/
theorem thirdMixedCellRadius_lower (b : ℝ) (hb : 24 ≤ b) (M : ℕ) {L : ℕ} (hL : 0 < L) :
    fourthCellConstant L/b^(2*M+1) ≤ thirdMixedCellRadius b M L := by
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  let N := firstNextReturnHorizon b M
  let H := thirdSelfHorizon b M
  let c := thirdCellConstant L
  let C := fourthCellConstant L
  let e := secondOrbitCellRadius b M L
  let P := b^(2*M+1)
  have hC := (fourthCellConstant_pos hL).le
  have hC₁ : C ≤ c/32 := (min_le_left _ _).trans (min_le_left _ _)
  have hC₂ : C ≤ c*initialVelocityMargin/16384 := (min_le_left _ _).trans (min_le_right _ _)
  have hC₃ : C ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hC₄ : C ≤ 1/(4*Real.pi) := (min_le_right _ _).trans (min_le_right _ _)
  have hN : 0 < (N:ℝ) := by exact_mod_cast nextHorizon_pos b hb M
  have hH : 0 < (H:ℝ) := by
    change 0 < ((N^2:ℕ):ℝ)
    rw [Nat.cast_pow]
    positivity
  have hNle : (N:ℝ) ≤ b^M := by
    have hN₁ : 1 ≤ (N:ℝ) := by exact_mod_cast nextHorizon_pos b hb M
    exact (by
      simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right hN₁ hN.le :
      (N:ℝ) ≤ (N:ℝ)^2).trans (firstNextReturnHorizon_bounds b hb M).2
  have hHle : (H:ℝ) ≤ b^M := by
    simpa only [H,thirdSelfHorizon,Nat.cast_pow] using (firstNextReturnHorizon_bounds b hb M).2
  have hNHle : (b*(N:ℝ))*(H:ℝ) ≤ P := by
    calc
      _ ≤ (b*b^M)*b^M := mul_le_mul
        (mul_le_mul_of_nonneg_left hNle hb₀.le) hHle hH.le (by positivity)
      _ = _ := by dsimp only [P]; rw [pow_succ,mul_comm 2 M,pow_mul,pow_two]; ring
  have hP₁ : b*(N:ℝ) ≤ P := by
    have hH₁ : 1 ≤ (H:ℝ) := by exact_mod_cast (show 0 < H by exact_mod_cast hH)
    have hbase : b*(N:ℝ) ≤ (b*(N:ℝ))*(H:ℝ) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hH₁ (show 0 ≤ b*(N:ℝ) by positivity)
    exact hbase.trans hNHle
  have he : c/(b*(N:ℝ)) ≤ e := secondOrbitCellRadius_lower b hb M hL
  have hd0 : C/P ≤ e/32 := by
    calc
      _ ≤ C/(b*(N:ℝ)) := div_le_div_of_nonneg_left hC (by positivity) hP₁
      _ ≤ (c/32)/(b*(N:ℝ)) := div_le_div_of_nonneg_right hC₁ (by positivity)
      _ = (c/(b*(N:ℝ)))/32 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right he (by norm_num)
  have hd1 : C/P ≤ (e*initialVelocityMargin/(8192*(H:ℝ)))/2 := by
    have hη := initialVelocityMargin_pos
    calc
      _ ≤ C/((b*(N:ℝ))*(H:ℝ)) := div_le_div_of_nonneg_left hC (by positivity) hNHle
      _ ≤ (c*initialVelocityMargin/16384)/((b*(N:ℝ))*(H:ℝ)) :=
        div_le_div_of_nonneg_right hC₂ (by positivity)
      _ = ((c/(b*(N:ℝ)))*initialVelocityMargin/(8192*(H:ℝ)))/2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right he hη.le) (by positivity)) (by norm_num)
  have hcb : C/P ≤ 1/(8*b) := by
    have h := pow_le_pow_right₀ hb₁ (show 1 ≤ 2*M+1 by omega)
    rw [pow_one] at h
    exact (div_le_div_of_nonneg_left hC hb₀ h).trans
      ((div_le_div_of_nonneg_right hC₃ hb₀.le).trans_eq (by ring))
  have hcw : C/P ≤ firstHigherWidth b M/16 := by
    have h := pow_le_pow_right₀ hb₁ (show 2*M ≤ 2*M+1 by omega)
    calc
      _ ≤ C/b^(2*M) := div_le_div_of_nonneg_left hC (by positivity) h
      _ ≤ (1/(4*Real.pi))/b^(2*M) := div_le_div_of_nonneg_right hC₄ (by positivity)
      _ = ((4/Real.pi)*((b⁻¹)^2)^M)/16 := by
        rw [← pow_mul,inv_pow]
        ring
      _ ≤ _ := by
        unfold firstHigherWidth
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (by positivity)) (by positivity)) (by norm_num)
  change C/P ≤ min (min (e/16) (e*initialVelocityMargin/(8192*(H:ℝ)))/2) (min (1/(8*b)) _)
  rw [← min_div_div_right (by norm_num : (0:ℝ)≤2)]
  exact le_min (le_min (hd0.trans_eq (by ring)) hd1) (le_min hcb hcw)

private theorem fourthWidth_power_bound (b : ℝ) (hb : 24 ≤ b) {M n : ℕ}
    (hn : 80*firstNextReturnHorizon b M ≤ n) : secondBaseDiameter b n*b^(4*M+1) ≤ 3/b := by
  have hb₀ : 0 < b := by linarith
  have hi : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ b)
  have hπ : 8/Real.pi ≤ 3 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_gt_three])
  have hNm : M+1 ≤ firstNextReturnHorizon b M :=
    (Nat.lt_pow_self (show 1 < (4:ℕ) by decide)).trans_le (firstNextReturnHorizon_bounds b hb M).1
  let q := 4*M+1
  have hp : (b⁻¹)^(n/2) ≤ (b⁻¹)^(q+1) :=
    pow_le_pow_of_le_one (by positivity) hi (by dsimp [q]; omega)
  have hw : secondBaseDiameter b n ≤ 3*(b⁻¹)^(q+1) :=
    mul_le_mul hπ hp (by positivity) (by norm_num)
  have he : ((b⁻¹)^(q+1))*b^q=b⁻¹ := by
    rw [pow_succ,show (b⁻¹)^q*b⁻¹*b^q=(b⁻¹)^q*b^q*b⁻¹ by ring,
      ← mul_pow,inv_mul_cancel₀ hb₀.ne',one_pow,one_mul]
  exact (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ b^q)).trans_eq
    (by rw [mul_assoc,he,div_eq_mul_inv])

/-- The polynomial fourth horizon and the explicit fourth radius
meet both exclusion budgets, thanks to the third exponential width. -/
theorem fourthSelf_exclusion_budgets (b σ : ℝ) (hb : 24 ≤ b) (hσ : 0 < σ)
    {M n L : ℕ} (hL : 0 < L) (hn : 80*firstNextReturnHorizon b M ≤ n)
    (hD : 33/σ ≤ b) (hV : 36864/(fourthCellConstant L*initialVelocityMargin) ≤ b) :
    let N := fourthSelfHorizon b M
    let w := secondBaseDiameter b n
    let d := thirdMixedCellRadius b M L
    let ρ := fourthSelfCellRadius b M L
    0 < ρ ∧ 10*w+w ≤ σ/(N:ℝ)^2 ∧
      128*(N:ℝ)*(10*w+2*w+4*2*ρ)/(initialVelocityMargin/2) < 2*d-4*ρ := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  have hη := initialVelocityMargin_pos
  let N := fourthSelfHorizon b M
  let w := secondBaseDiameter b n
  let d := thirdMixedCellRadius b M L
  let ρ := fourthSelfCellRadius b M L
  let c := fourthCellConstant L
  let E := b^(2*M+1)
  have hE : 0 < E := by dsimp [E]; positivity
  have hc := fourthCellConstant_pos hL
  have hd' : c/E ≤ d := thirdMixedCellRadius_lower b hb M hL
  have hd : 0 < d := (div_pos hc hE).trans_le hd'
  have hw := (secondBaseDiameter_pos b hb₀ n).le
  have hN : 0 < (N:ℝ) := by
    have h := nextHorizon_pos b hb M
    have h' : 0 < N := by unfold N fourthSelfHorizon thirdSelfHorizon; positivity
    exact_mod_cast h'
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ₁ : ρ ≤ d/16 := min_le_left _ _
  have hρ₂ : ρ ≤ d*initialVelocityMargin/(8192*(N:ℝ)) := min_le_right _ _
  have hHle : ((thirdSelfHorizon b M:ℕ):ℝ) ≤ b^M := by
    simpa only [thirdSelfHorizon,Nat.cast_pow] using (firstNextReturnHorizon_bounds b hb M).2
  have hNle : (N:ℝ) ≤ b^(2*M) := by
    change (((thirdSelfHorizon b M)^2:ℕ):ℝ) ≤ _
    rw [Nat.cast_pow]
    calc
      _ ≤ (b^M)^2 := pow_le_pow_left₀ (by positivity) hHle 2
      _ = _ := by rw [← pow_mul,mul_comm M 2]
  have hp := fourthWidth_power_bound b hb hn
  have hNN : (N:ℝ)^2 ≤ b^(4*M+1) := by
    refine (pow_le_pow_left₀ hN.le hNle 2).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hb₁ (by omega)
  have hWNN : w*(N:ℝ)^2 ≤ 3/b := (mul_le_mul_of_nonneg_left hNN hw).trans hp
  have hσ' : 33/b ≤ σ := (div_le_iff₀ hb₀).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hσ).mp hD)
  have hgap : 10*w+w ≤ σ/(N:ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hN)).mpr
    calc
      _ = 11*(w*(N:ℝ)^2) := by ring
      _ ≤ 11*(3/b) := mul_le_mul_of_nonneg_left hWNN (by norm_num)
      _ = 33/b := by ring
      _ ≤ σ := hσ'
  have hP : (N:ℝ)*E ≤ b^(4*M+1) := by
    calc
      _ ≤ b^(2*M)*E := mul_le_mul_of_nonneg_right hNle hE.le
      _ = _ := by dsimp only [E]; rw [←pow_add]; congr 1; omega
  have hP' : (w*(N:ℝ))*E ≤ 3/b := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hP hw).trans hp
  have hV' : 9216/(b*initialVelocityMargin) ≤ c/4 := by
    have h := (div_le_iff₀ (mul_pos hc hη)).mp hV
    apply (div_le_iff₀ (mul_pos hb₀ hη)).mpr
    rw [show (9216:ℝ)=36864/4 by norm_num,
      show c/4*(b*initialVelocityMargin)=b*(c*initialVelocityMargin)/4 by ring]
    exact div_le_div_of_nonneg_right h (by norm_num)
  have hterm0 : 3072*(N:ℝ)*w/initialVelocityMargin ≤ d/4 := by
    have h' : (3072*(N:ℝ)*w/initialVelocityMargin)*E ≤ c/4 := by
      calc
        _ = (3072/initialVelocityMargin)*((w*(N:ℝ))*E) := by ring
        _ ≤ (3072/initialVelocityMargin)*(3/b) :=
          mul_le_mul_of_nonneg_left hP' (by positivity)
        _ = 9216/(b*initialVelocityMargin) := by ring
        _ ≤ _ := hV'
    have hh : 3072*(N:ℝ)*w/initialVelocityMargin ≤ c/E/4 := by
      rw [show c/E/4=(c/4)/E by ring]
      exact (le_div_iff₀ hE).mpr h'
    exact hh.trans (div_le_div_of_nonneg_right hd' (by norm_num))
  have hterm1 : 2048*(N:ℝ)*ρ/initialVelocityMargin ≤ d/4 := by
    apply (div_le_iff₀ hη).mpr
    have h := (le_div_iff₀ (show 0 < 8192*(N:ℝ) by positivity)).mp hρ₂
    rw [show 2048*(N:ℝ)*ρ=(ρ*(8192*(N:ℝ)))/4 by ring,
      show d/4*initialVelocityMargin=d*initialVelocityMargin/4 by ring]
    exact div_le_div_of_nonneg_right h (by norm_num)
  refine ⟨hρ,hgap,?_⟩
  change 128*(N:ℝ)*(10*w+2*w+4*2*ρ)/(initialVelocityMargin/2) < 2*d-4*ρ
  rw [show 128*(N:ℝ)*(10*w+2*w+4*2*ρ)/(initialVelocityMargin/2)=
    3072*(N:ℝ)*w/initialVelocityMargin+2048*(N:ℝ)*ρ/initialVelocityMargin by ring]
  linarith only [hterm0,hterm1,hρ₁,hd]

/-- The actual third region self-separates through the fourth
horizon on a concrete positive-measure subcell. -/
theorem concrete_fourth_self_separation (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ : ℕ) (hM : 0 < M) (hspace : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 0 < K₂) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n : ℕ) (t s : ℝ),
        let d := thirdMixedCellRadius b M L
        let ρ := fourthSelfCellRadius b M L
        let U := Ioo (t-2*d) (t+2*d)
        let W := Ioo (s-2*ρ) (s+2*ρ)
        let a := scaleAnisotropy b (by linarith)
        M < m ∧ 40*(M+2) ≤ m ∧ m ≤ firstNextReturnHorizon b M ∧ m < n ∧
        2*K₂*n ≤ thirdSelfHorizon b M ∧ 80*firstNextReturnHorizon b M ≤ n ∧
        0 < ρ ∧ 0 < volume W ∧ W⊆U ∧ U⊆Ioo (1/8) (3/8) ∧
        ∃ D : MovingArcs U (secondBaseDiameter b n) (initialVelocityMargin/2) 2,
          (∀ τ∈U, D.region τ=thirdHigherCritical b (α,a,τ) M m n ∧
            ThirdOverlapOrbitControl b (α,a,τ) M m n L (2*K₁*m) ∧
            ThirdSeedSeparationData b (α,a,τ) M m n L (2*K₁*m) (2*K₂*n)) ∧
          ∀ τ∈W, ∀ k : ℕ, 0 < k → k ≤ fourthSelfHorizon b M →
            ∀ x∈thirdHigherCritical b (α,a,τ) M m n, ∀ y∈thirdHigherCritical b (α,a,τ) M m n,
              10*secondBaseDiameter b n < dist y (x+(k:ℤ) • (α:UnitAddCircle)) := by
  obtain ⟨A,hA,h⟩ := concrete_thirdMovingArcs_on_cell σ hσ M L K₁ K₂ hM hspace hK₁ hK₂
  let J := 33/σ
  let Q := 36864/(fourthCellConstant L*initialVelocityMargin)
  refine ⟨max A (max J Q),hA.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  have hbA : A ≤ b := (le_max_left _ _).trans hb
  have hbJ : J ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbQ : Q ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  obtain ⟨hb',m,n,t,hm,htime,hmN,hn,hnup,hnlow,hd,_,hsub,D,hD⟩ := h b hbA α hα
  let d := thirdMixedCellRadius b M L
  let ρ := fourthSelfCellRadius b M L
  let U := Ioo (t-2*d) (t+2*d)
  let N := fourthSelfHorizon b M
  let w := secondBaseDiameter b n
  obtain ⟨hρ,hgap,hbudget⟩ := fourthSelf_exclusion_budgets b σ hb' hσ (by omega) hnlow hbJ hbQ
  have hKU : Icc (t-d) (t+d)⊆U := by
    intro x hx
    exact ⟨lt_of_lt_of_le (by linarith only [hd]) hx.1,lt_of_le_of_lt hx.2 (by linarith only [hd])⟩
  have hbudget' :
      128*(N:ℝ)*(10*w+2*w+4*2*ρ)/(initialVelocityMargin/2) < (t+d)-(t-d)-4*ρ := by
    convert hbudget using 1; ring
  have hw : 0 ≤ w := (secondBaseDiameter_pos b (by linarith) n).le
  obtain ⟨s,hs,hsep⟩ := D.surviving_cell (by linarith only [initialVelocityMargin_pos])
    (by norm_num) hKU hρ hσ hα N hw (by positivity) hgap hbudget'
  let W := Ioo (s-2*ρ) (s+2*ρ)
  have hWU : W⊆U := hs.trans (Ioo_subset_Icc_self.trans hKU)
  have hμ : 0 < volume W := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith only [hρ])
  refine ⟨hb',m,n,t,s,hm,htime,hmN,hn,hnup,hnlow,hρ,hμ,hWU,hsub,D,fun τ hτ => ⟨(hD τ hτ).1,(hD τ hτ).2.1,(hD τ hτ).2.2.1⟩,?_⟩
  intro τ hτ k hk hkN
  have hs' := hsep τ hτ k hk hkN
  rw [(hD τ (hWU hτ)).1] at hs'
  exact hs'

#print axioms thirdMixedCellRadius_lower
#print axioms fourthSelf_exclusion_budgets
#print axioms concrete_fourth_self_separation

end
end AutonomousStrange.BaseProjective
