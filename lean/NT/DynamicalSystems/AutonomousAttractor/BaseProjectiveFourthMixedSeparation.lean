import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFourthCleanWindows

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

/-- The literal fourth pre-collision overlap uses the actual third
critical set. -/
def fourthOverlap (b : ℝ) (p : Parameter) (M m n q : ℕ) : Set Torus :=
  criticalOverlap b p (thirdHigherCritical b p M m n) q

def fourthHigherCritical (b : ℝ) (p : Parameter) (M m n q : ℕ) : Set UnitAddCircle :=
  interior (Prod.fst '' fourthOverlap b p M m n q)

theorem fourthHigherCritical_subset_third (b : ℝ) (p : Parameter) (M m n q : ℕ) :
    fourthHigherCritical b p M m n q ⊆ thirdHigherCritical b p M m n := by
  intro θ hθ
  obtain ⟨z,hz,rfl⟩ := interior_subset hθ
  exact criticalOverlap_phase_mem b p _ q hz

structure FourthMixedSeedSeparation (b : ℝ) (p : Parameter) (M m n q : ℕ) : Prop where
  initial : mixedSeedGap (thirdHigherCritical b p M m n) (firstCritical b p.2.2)
    (p.1:UnitAddCircle) M q (1/(2*b))
  first : mixedSeedGap (thirdHigherCritical b p M m n) (firstHigherCritical b p M)
    (p.1:UnitAddCircle) m q (firstHigherWidth b M)
  second : mixedSeedGap (thirdHigherCritical b p M m n) (secondHigherCritical b p M m)
    (p.1:UnitAddCircle) n q (secondBaseDiameter b m)

def fourthMixedCellRadius (b : ℝ) (M m L : ℕ) : ℝ :=
  min (fourthSelfCellRadius b M L/2)
    (min (1/(8*b)) (min (firstHigherWidth b M/16) (secondBaseDiameter b m/16)))

private theorem fourth_candidate_block_room (b : ℝ) (hb : 24 ≤ b) (M n K : ℕ)
    (hK : 0 < K) (hn : n ≤ thirdSelfHorizon b M) (hH : 512*K ≤ thirdSelfHorizon b M) :
    fourthCandidateSpan n ≤ fourthSelfHorizon b M/(4*K) ∧
      128*thirdSelfHorizon b M ≤ fourthSelfHorizon b M/(4*K) := by
  let H := thirdSelfHorizon b M
  have hH₁ : 1 ≤ H := by
    have h := (pow_pos (by decide : (0:ℕ)<4) M).trans_le (firstNextReturnHorizon_bounds b hb M).1
    unfold H thirdSelfHorizon
    exact pow_pos h _
  have hspan : fourthCandidateSpan n ≤ 128*H := by unfold fourthCandidateSpan; omega
  have hroom : 128*H ≤ fourthSelfHorizon b M/(4*K) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4*K)).mpr
    change (128*H)*(4*K) ≤ H^2
    rw [show (128*H)*(4*K)=(512*K)*H by ring,pow_two]
    exact Nat.mul_le_mul_right _ hH
  exact ⟨hspan.trans hroom,hroom⟩

/-- One fixed fourth return on one explicit positive-measure open
cell, preserving all the earlier self and mixed gaps and avoiding
all three earlier windows for both seed shifts. -/
theorem concrete_fourth_with_fixed_seeds (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ K₃ : ℕ) (hM : 0 < M) (hspace : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 0 < K₃) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q : ℕ) (s : ℝ),
        let e := fourthMixedCellRadius b M m L
        let V := Ioo (s-2*e) (s+2*e)
        M < m ∧ 40*(M+2) ≤ m ∧ m ≤ firstNextReturnHorizon b M ∧ m < n ∧
        80*firstNextReturnHorizon b M ≤ n ∧ 2*K₂*n ≤ thirdSelfHorizon b M ∧
        n < q ∧ 128*thirdSelfHorizon b M ≤ q ∧
        fourthSelfHorizon b M/(4*K₃) ≤ q ∧ 2*K₃*q ≤ fourthSelfHorizon b M ∧
        0 < e ∧ IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          ThirdOverlapOrbitControl b p M m n L (2*K₁*m) ∧
          ThirdSeedSeparationData b p M m n L (2*K₁*m) (2*K₂*n) ∧
          (∀ k : ℕ, 0 < k → k ≤ fourthSelfHorizon b M →
            ∀ x∈thirdHigherCritical b p M m n, ∀ y∈thirdHigherCritical b p M m n,
              10*secondBaseDiameter b n < dist y (x+(k:ℤ) • (α:UnitAddCircle))) ∧
          FourthMixedSeedSeparation b p M m n q := by
  obtain ⟨A,hA,h⟩ := concrete_fourth_self_separation σ hσ M L K₁ K₂ hM hspace hK₁ (by omega)
  let Q : ℕ := 512*K₃
  let G := ((4*608)/Real.pi)/initialVelocityMargin
  refine ⟨max A (max ((Q:ℝ)^2) G),hA.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  have hbA : A ≤ b := (le_max_left _ _).trans hb
  have hbQ : (Q:ℝ)^2 ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbG : G ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  have hb₀ : 0 < b := by linarith only [hA.trans hbA]
  let a := scaleAnisotropy b hb₀
  let ω := (α:UnitAddCircle)
  have hQf : Q ≤ ⌊Real.sqrt b⌋₊ := Nat.le_floor ((Real.le_sqrt (by positivity) hb₀.le).mpr hbQ)
  have hQ₀ : 0 < Q := by unfold Q; positivity
  have hFloor : 1 ≤ ⌊Real.sqrt b⌋₊ := hQ₀.trans_le hQf
  let N := firstNextReturnHorizon b M
  let H := thirdSelfHorizon b M
  let F := fourthSelfHorizon b M
  have hQN : Q ≤ N := hQf.trans (by
    unfold N firstNextReturnHorizon
    simpa only [pow_one] using (pow_le_pow_right₀ hFloor hM :
      (⌊Real.sqrt b⌋₊:ℕ)^1 ≤ (⌊Real.sqrt b⌋₊:ℕ)^M))
  have hQH : Q ≤ H := hQN.trans (by
    change N≤N^2
    have hN₁ : 1 ≤ N := hQ₀.trans_le hQN
    simpa only [one_mul,pow_two] using Nat.mul_le_mul_right N hN₁)
  obtain ⟨hb',m,n,t,s,hm,htime,hmN,hn,hnup,hnlow,hρ,_,hWU,hUsub,D₃,hD,hSelf⟩ := h b hbA α hα
  let d := thirdMixedCellRadius b M L
  let ρ := fourthSelfCellRadius b M L
  let U := Ioo (t-2*d) (t+2*d)
  let W := Ioo (s-2*ρ) (s+2*ρ)
  let P := F/(4*K₃)
  let T := fourthCandidateSpan n
  let w₁ := firstHigherWidth b M
  let w₂ := secondBaseDiameter b m
  have hs : s∈W := ⟨by linarith only [hρ],by linarith only [hρ]⟩
  have hsU := hWU hs
  have hwin : U⊆initialTwistWindow := fun _ hu => Ioo_subset_Icc_self (hUsub hu)
  have hnH : n ≤ H := (show n≤2*K₂*n from by
    conv_lhs => rw [← one_mul n]
    exact Nat.mul_le_mul_right _ (by omega)).trans hnup
  obtain ⟨hTP,hPbig⟩ := fourth_candidate_block_room b hb' M n K₃ hK₃ hnH hQH
  obtain ⟨q₀,hq₀,hI₀,hI₁,hI₂⟩ :=
    fourth_clean_windows_at b α s hb' (hwin hsU) hM hm hn hspace htime hK₁ hK₂ (P:ℤ)
      (hD s hsU).2.1.earlier (hD s hsU).2.2
  change T≤P at hTP
  change 128*H≤P at hPbig
  let q := q₀.toNat
  have hqcast : (q:ℤ)=q₀ := Int.toNat_of_nonneg ((Int.natCast_nonneg P).trans hq₀.1)
  have hqP : P≤q := by
    exact_mod_cast (show (P:ℤ)≤(q:ℤ) by rw [hqcast]; exact hq₀.1)
  have hqT : q≤P+T := by
    exact_mod_cast (show (q:ℤ)≤((P+T:ℕ):ℤ) by rw [hqcast,Nat.cast_add]; exact hq₀.2)
  have hq : n<q := by omega
  have hqF : 2*K₃*q≤F := calc
    _ ≤ (2*K₃)*(2*P) := Nat.mul_le_mul_left _ (hqT.trans (by omega))
    _ = P*(4*K₃) := by ring
    _ ≤ _ := Nat.div_mul_le_self F _
  let e := fourthMixedCellRadius b M m L
  let V := Ioo (s-2*e) (s+2*e)
  have hw₁ : 0 < w₁ := firstHigherWidth_pos b hb₀ M
  have hw₂ : 0 < w₂ := secondBaseDiameter_pos b hb₀ m
  have he : 0 < e := lt_min (div_pos hρ (by norm_num))
    (lt_min (by positivity) (lt_min (div_pos hw₁ (by norm_num)) (div_pos hw₂ (by norm_num))))
  have heρ : e ≤ ρ/2 := min_le_left _ _
  have heb : e ≤ 1/(8*b) := (min_le_right _ _).trans (min_le_left _ _)
  have he₁ : e ≤ w₁/16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he₂ : e ≤ w₂/16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hVW : V⊆W := fun u hu => ⟨by linarith only [hu.1,heρ,hρ],by linarith only [hu.2,heρ,hρ]⟩
  have hVU : V⊆U := hVW.trans hWU
  have hVμ : 0 < volume V := isOpen_Ioo.measure_pos volume
    ⟨s,⟨by linarith only [he],by linarith only [he]⟩⟩
  have hErr₂ : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2 :=
    velocityError_halved_gap b 608 hb' (by norm_num) hbG
  have hErr₁ : 2*firstHigherVelocityError b ≤ initialVelocityMargin/2 := by
    have hle : firstHigherVelocityError b ≤ secondHigherVelocityError b := by
      unfold firstHigherVelocityError secondHigherVelocityError
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) Real.pi_pos.le) (by positivity)
    exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans hErr₂
  have hNR (u : ℝ) (hu : u∈U) : initialNoShortReturn b u ω M := (hD u hu).2.1.earlier.initial
  have hsecond (u : ℝ) (hu : u∈U) : SecondOverlapOrbitControl b (α,a,u) M m L :=
    (hD u hu).2.1.earlier
  have hsp : 40*(M+2) ≤ L+1 := by omega
  let D₁ := firstHigherMovingArcs b α hb' hM (isOpen_Ioo : IsOpen U) hwin hNR hErr₁
  let D₂ := secondHigherMovingArcs b α hb' hM hm hsp htime (isOpen_Ioo : IsOpen U) hwin hsecond hErr₂
  have hR₁ (u : ℝ) (hu : u∈U) : D₁.region u=firstHigherCritical b (α,a,u) M :=
    firstHigherMovingArcs_region b α hb' hM isOpen_Ioo hwin hNR hErr₁ hu
  have hR₂ (u : ℝ) (hu : u∈U) : D₂.region u=secondHigherCritical b (α,a,u) M m :=
    secondHigherMovingArcs_region b α hb' hM hm hsp htime isOpen_Ioo hwin hsecond hErr₂ hu
  refine ⟨hb',m,n,q,s,hm,htime,hmN,hn,hnlow,hnup,hq,hPbig.trans hqP,hqP,hqF,
    he,isOpen_Ioo,hVμ,hVU.trans hUsub,?_⟩
  intro u hu
  let p : Parameter := (α,a,u)
  have huU := hVU hu
  have hnear : |u-s|<2*e := abs_lt.mpr ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  have hnear₀ : |u-s|<1/(4*b) := by
    linarith only [hnear,heb,show 2*(1/(8*b))=1/(4*b) by ring]
  have hnear₁ : |u-s|≤w₁/8 := by linarith only [hnear,he₁]
  have hnear₂ : |u-s|≤w₂/8 := by linarith only [hnear,he₂]
  have h₂ := thirdHigherCritical_subset_second b p M m n
  have h₁ := h₂.trans (secondHigherCritical_subset_first b p M m)
  have h₀ := h₁.trans (firstHigherCritical_subset_initial b p M)
  refine ⟨(hD u huU).2.1,(hD u huU).2.2,hSelf u (hVW hu),?_⟩
  constructor
  · apply mixedSeedGap_of_clean_window h₀ ω M (q:ℤ) (1/(2*b))
    intro k hk
    rw [hqcast] at hk
    exact initialCleanWindow_stable b hb' ω (hwin hsU) (hwin huU) hnear₀ k (hI₀ k hk)
  · apply mixedSeedGap_of_clean_window h₁ ω m (q:ℤ) w₁
    intro k hk
    rw [hqcast] at hk
    have hf := hI₁ k hk
    rw [←hR₁ s hsU] at hf
    have hg := D₁.cleanWindow_stable hw₁ subset_rfl (convex_Ioo _ _) huU hsU hnear₁ ω k hf
    rw [hR₁ u huU] at hg
    exact hg
  · apply mixedSeedGap_of_clean_window h₂ ω n (q:ℤ) w₂
    intro k hk
    rw [hqcast] at hk
    have hf := hI₂ k hk
    rw [←hR₂ s hsU] at hf
    have hg := D₂.cleanWindow_stable hw₂ subset_rfl (convex_Ioo _ _) huU hsU hnear₂ ω k hf
    rw [hR₂ u huU] at hg
    exact hg

#print axioms fourthHigherCritical_subset_third
#print axioms concrete_fourth_with_fixed_seeds

end
end AutonomousStrange.BaseProjective
