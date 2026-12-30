import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFifthCleanWindows
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveExclusionPartition

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

def fifthOverlap (b : ℝ) (p : Parameter) (M m n q r : ℕ) : Set Torus :=
  criticalOverlap b p (fourthHigherCritical b p M m n q) r

def fifthHigherCritical (b : ℝ) (p : Parameter) (M m n q r : ℕ) : Set UnitAddCircle :=
  interior (Prod.fst '' fifthOverlap b p M m n q r)

theorem fifthHigherCritical_subset_fourth (b : ℝ) (p : Parameter) (M m n q r : ℕ) :
    fifthHigherCritical b p M m n q r ⊆ fourthHigherCritical b p M m n q := by
  intro θ hθ
  obtain ⟨z,hz,rfl⟩ := interior_subset hθ
  exact criticalOverlap_phase_mem b p _ r hz

structure FifthMixedSeedSeparation (b : ℝ) (p : Parameter) (M m n q r : ℕ) : Prop where
  initial : mixedSeedGap (fourthHigherCritical b p M m n q) (firstCritical b p.2.2)
    (p.1:UnitAddCircle) M r (1/(2*b))
  first : mixedSeedGap (fourthHigherCritical b p M m n q) (firstHigherCritical b p M)
    (p.1:UnitAddCircle) m r (firstHigherWidth b M)
  second : mixedSeedGap (fourthHigherCritical b p M m n q) (secondHigherCritical b p M m)
    (p.1:UnitAddCircle) n r (secondBaseDiameter b m)
  third : mixedSeedGap (fourthHigherCritical b p M m n q) (thirdHigherCritical b p M m n)
    (p.1:UnitAddCircle) q r (secondBaseDiameter b n)

def fifthMixedCellRadius (b : ℝ) (M m n L : ℕ) : ℝ :=
  min (fifthSelfCellRadius b M m L/2)
    (min (1/(8*b)) (min (firstHigherWidth b M/16)
      (min (secondBaseDiameter b m/16) (secondBaseDiameter b n/16))))

private theorem fifth_candidate_block_room (b : ℝ) (hb : 24 ≤ b) (M q K : ℕ)
    (hK : 0 < K) (hq : q ≤ fourthSelfHorizon b M) (hF : 512*K ≤ fourthSelfHorizon b M) :
    fifthCandidateSpan q ≤ fifthSelfHorizon b M/(4*K) ∧
      128*fourthSelfHorizon b M ≤ fifthSelfHorizon b M/(4*K) := by
  let F := fourthSelfHorizon b M
  have hF₁ : 1 ≤ F := by
    have h := (pow_pos (by decide : (0:ℕ)<4) M).trans_le (firstNextReturnHorizon_bounds b hb M).1
    unfold F fourthSelfHorizon thirdSelfHorizon
    exact pow_pos (pow_pos h _) _
  have hspan : fifthCandidateSpan q ≤ 128*F := by unfold fifthCandidateSpan; omega
  have hroom : 128*F ≤ fifthSelfHorizon b M/(4*K) := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4*K)).mpr
    change (128*F)*(4*K) ≤ F^2
    rw [show (128*F)*(4*K)=(512*K)*F by ring,pow_two]
    exact Nat.mul_le_mul_right _ hF
  exact ⟨hspan.trans hroom,hroom⟩

/-- Bounds common to every admissible fifth choice on a branch. -/
def FifthReturnTimeBounds (b : ℝ) (M q K r : ℕ) : Prop :=
  q < r ∧ 128*fourthSelfHorizon b M ≤ r ∧
    fifthSelfHorizon b M/(4*K) ≤ r ∧ 2*K*r ≤ fifthSelfHorizon b M

/-- A labelled, self-separated family in the full fourth parent
cell, with the loss charged to the two inset ends and the padded
fifth exclusion. -/
def FifthRetainedParentFamily (b α : ℝ) (hb : 0 < b) (M m n q L K₁ K₂ K₄ : ℕ) (s : ℝ) : Prop :=
  let d := fourthMixedCellRadius b M m L
  let δ := min (fifthMixedCellRadius b M m n L) (fifthSelfCellRadius b M m L)
  let U := Ioo (s-2*d) (s+2*d)
  let A := fifthSelfHorizon b M
  let w := secondBaseDiameter b q
  ∃ (C : ℕ) (keep : Fin C→Bool) (label : Fin C→ℕ) (left right : Fin C→ℝ),
    0 < C ∧ (C:ℝ) ≤ (4*d-2*δ)/δ+1 ∧
    (∀ j, Ioo (left j) (right j)⊆U ∧ left j < right j ∧ right j-left j ≤ δ ∧
      right j-left j=(4*d-2*δ)/(C:ℝ)) ∧
    Pairwise (fun i j => Disjoint (Ioo (left i) (right i)) (Ioo (left j) (right j))) ∧
    volume (U \ ⋃ j, if keep j then Ioo (left j) (right j) else ∅) ≤
      ENNReal.ofReal (2*δ)+ENNReal.ofReal (128*(A:ℝ)*(12*w+8*δ)/(initialVelocityMargin/2)) ∧
    ∀ j, keep j=true → ∀ τ∈Ioo (left j) (right j),
      let p : Parameter := (α,scaleAnisotropy b hb,τ)
      FifthReturnTimeBounds b M q K₄ (label j) ∧
      FourthOverlapOrbitControl b p M m n q L (2*K₁*m) (2*K₂*n) ∧
      thirdRegionSelfSeparation b p M m n (fourthSelfHorizon b M) ∧
      (∀ k : ℕ, 0 < k → k ≤ A →
        ∀ x∈fourthHigherCritical b p M m n q, ∀ y∈fourthHigherCritical b p M m n q,
          10*w < dist y (x+(k:ℤ) • (α:UnitAddCircle))) ∧
      FifthMixedSeedSeparation b p M m n q (label j)

/-- A fifth return works on an explicit open cell, and finitely
many fixed fifth returns work on disjoint subintervals covering the
whole fifth self-separation interval up to a null set. -/
theorem concrete_fifth_with_branch_partition (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ K₃ K₄ : ℕ) (hM : 0 < M) (hspace : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 64 ≤ K₃) (hK₄ : 0 < K₄) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q r : ℕ) (v : ℝ),
        let e := fifthMixedCellRadius b M m n L
        let V := Ioo (v-2*e) (v+2*e)
        M < m ∧ 40*(M+2) ≤ m ∧ m ≤ firstNextReturnHorizon b M ∧ m < n ∧
        80*firstNextReturnHorizon b M ≤ n ∧ 2*K₂*n ≤ thirdSelfHorizon b M ∧ n < q ∧
        128*thirdSelfHorizon b M ≤ q ∧ 2*K₃*q ≤ fourthSelfHorizon b M ∧
        q < r ∧ 128*fourthSelfHorizon b M ≤ r ∧
        fifthSelfHorizon b M/(4*K₄) ≤ r ∧ 2*K₄*r ≤ fifthSelfHorizon b M ∧
        0 < e ∧ IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        (∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          FourthOverlapOrbitControl b p M m n q L (2*K₁*m) (2*K₂*n) ∧
          thirdRegionSelfSeparation b p M m n (fourthSelfHorizon b M) ∧
          (∀ k : ℕ, 0 < k → k ≤ fifthSelfHorizon b M →
            ∀ x∈fourthHigherCritical b p M m n q, ∀ y∈fourthHigherCritical b p M m n q,
              10*secondBaseDiameter b q < dist y (x+(k:ℤ) • (α:UnitAddCircle))) ∧
          FifthMixedSeedSeparation b p M m n q r) ∧
        let W := Ioo (v-2*fifthSelfCellRadius b M m L) (v+2*fifthSelfCellRadius b M m L)
        (∃ (C : ℕ) (label : Fin C→ℕ) (left right : Fin C→ℝ),
          0 < C ∧ (C:ℝ) ≤ 4*fifthSelfCellRadius b M m L/e+1 ∧
          (∀ j, Ioo (left j) (right j)⊆W ∧ left j < right j ∧ right j-left j ≤ e ∧
            right j-left j=4*fifthSelfCellRadius b M m L/(C:ℝ)) ∧
          Pairwise (fun i j => Disjoint (Ioo (left i) (right i)) (Ioo (left j) (right j))) ∧
          volume (⋃ j, Ioo (left j) (right j))=volume W ∧
          ∀ j, ∀ τ∈Ioo (left j) (right j),
            let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
            FifthReturnTimeBounds b M q K₄ (label j) ∧
            FourthOverlapOrbitControl b p M m n q L (2*K₁*m) (2*K₂*n) ∧
            thirdRegionSelfSeparation b p M m n (fourthSelfHorizon b M) ∧
            (∀ k : ℕ, 0 < k → k ≤ fifthSelfHorizon b M →
              ∀ x∈fourthHigherCritical b p M m n q, ∀ y∈fourthHigherCritical b p M m n q,
                10*secondBaseDiameter b q < dist y (x+(k:ℤ) • (α:UnitAddCircle))) ∧
            FifthMixedSeedSeparation b p M m n q (label j)) ∧
        ∃ s : ℝ,
          Ioo (s-2*fourthMixedCellRadius b M m L) (s+2*fourthMixedCellRadius b M m L) ⊆ initialTwistWindow ∧
          FifthRetainedParentFamily b α (by linarith) M m n q L K₁ K₂ K₄ s := by
  obtain ⟨A,hA,h⟩ := concrete_fifth_self_separation σ hσ M L K₁ K₂ K₃
    hM hspace hK₁ hK₂ (by omega)
  let Q : ℕ := 512*K₄
  let G := ((4*608)/Real.pi)/initialVelocityMargin
  let D₀ := 33/σ
  let B₀ := 36864/(fifthCellConstant L*initialVelocityMargin)
  refine ⟨max A (max ((Q:ℝ)^2) (max G (max D₀ B₀))),hA.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  have hbA : A ≤ b := (le_max_left _ _).trans hb
  have hbQ : (Q:ℝ)^2 ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbTail : max G (max D₀ B₀) ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  have hbG : G ≤ b := (le_max_left _ _).trans hbTail
  have hbD₀ : D₀ ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hbTail)
  have hbB₀ : B₀ ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hbTail)
  have hb₀ : 0 < b := by linarith only [hA.trans hbA]
  let a := scaleAnisotropy b hb₀
  let ω := (α:UnitAddCircle)
  have hQf : Q ≤ ⌊Real.sqrt b⌋₊ := Nat.le_floor ((Real.le_sqrt (by positivity) hb₀.le).mpr hbQ)
  have hQ₀ : 0 < Q := by unfold Q; positivity
  have hFloor : 1 ≤ ⌊Real.sqrt b⌋₊ := hQ₀.trans_le hQf
  let N := firstNextReturnHorizon b M
  let H := thirdSelfHorizon b M
  let F := fourthSelfHorizon b M
  let T₅ := fifthSelfHorizon b M
  have hQN : Q ≤ N := hQf.trans (by
    unfold N firstNextReturnHorizon
    simpa only [pow_one] using (pow_le_pow_right₀ hFloor hM :
      (⌊Real.sqrt b⌋₊:ℕ)^1 ≤ (⌊Real.sqrt b⌋₊:ℕ)^M))
  have hQH : Q ≤ H := hQN.trans (by
    change N ≤ N^2
    have hN₁ : 1 ≤ N := hQ₀.trans_le hQN
    simpa only [one_mul,pow_two] using Nat.mul_le_mul_right N hN₁)
  have hQF : Q ≤ F := hQH.trans (by
    change H ≤ H^2
    have hH₁ : 1 ≤ H := hQ₀.trans_le hQH
    simpa only [one_mul,pow_two] using Nat.mul_le_mul_right H hH₁)
  obtain ⟨hb',m,n,q,s,v,hm,htime,hmN,hn,hnlow,hq,hnu,hqlow,hqu,hρ,_,hWU,hUsub,D₄,hD,hSelf⟩ :=
    h b hbA α hα
  let d := fourthMixedCellRadius b M m L
  let ρ := fifthSelfCellRadius b M m L
  let U := Ioo (s-2*d) (s+2*d)
  let W := Ioo (v-2*ρ) (v+2*ρ)
  let P := T₅/(4*K₄)
  let T := fifthCandidateSpan q
  let w₁ := firstHigherWidth b M
  let w₂ := secondBaseDiameter b m
  let w₃ := secondBaseDiameter b n
  have hv : v∈W := ⟨by linarith only [hρ],by linarith only [hρ]⟩
  have hvU := hWU hv
  have hwin : U⊆initialTwistWindow := fun _ hu => Ioo_subset_Icc_self (hUsub hu)
  have hq_mult : q ≤ 2*K₃*q := by
    conv_lhs => rw [←one_mul q]
    exact Nat.mul_le_mul_right _ (by omega)
  have hqF : q ≤ F := hq_mult.trans hqu
  obtain ⟨hTP,hPbig⟩ := fifth_candidate_block_room b hb' M q K₄ hK₄ hqF hQF
  have htime₃ : 40*(M+m+4) ≤ n := by omega
  let e := fifthMixedCellRadius b M m n L
  let V := Ioo (v-2*e) (v+2*e)
  have hw₁ : 0 < w₁ := firstHigherWidth_pos b hb₀ M
  have hw₂ : 0 < w₂ := secondBaseDiameter_pos b hb₀ m
  have hw₃ : 0 < w₃ := secondBaseDiameter_pos b hb₀ n
  have he : 0 < e := lt_min (div_pos hρ (by norm_num))
    (lt_min (by positivity) (lt_min (div_pos hw₁ (by norm_num))
      (lt_min (div_pos hw₂ (by norm_num)) (div_pos hw₃ (by norm_num)))))
  have heρ : e ≤ ρ/2 := min_le_left _ _
  have heb : e ≤ 1/(8*b) := (min_le_right _ _).trans (min_le_left _ _)
  have he₁ : e ≤ w₁/16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he₂ : e ≤ w₂/16 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have he₃ : e ≤ w₃/16 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hVW : V⊆W := fun u hu => ⟨by linarith only [hu.1,heρ,hρ],by linarith only [hu.2,heρ,hρ]⟩
  have hVU : V⊆U := hVW.trans hWU
  have hVμ : 0 < volume V := isOpen_Ioo.measure_pos volume
    ⟨v,⟨by linarith only [he],by linarith only [he]⟩⟩
  have hErr₂ : 2*secondHigherVelocityError b ≤ initialVelocityMargin/2 :=
    velocityError_halved_gap b 608 hb' (by norm_num) hbG
  have hErr₁ : 2*firstHigherVelocityError b ≤ initialVelocityMargin/2 := by
    have hle : firstHigherVelocityError b ≤ secondHigherVelocityError b := by
      unfold firstHigherVelocityError secondHigherVelocityError
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) Real.pi_pos.le) (by positivity)
    exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans hErr₂
  have hthird (u : ℝ) (hu : u∈U) : ThirdOverlapOrbitControl b (α,a,u) M m n L (2*K₁*m) :=
    (hD u hu).2.1.earlier
  have hsecond (u : ℝ) (hu : u∈U) : SecondOverlapOrbitControl b (α,a,u) M m L :=
    (hthird u hu).earlier
  have hNR (u : ℝ) (hu : u∈U) : initialNoShortReturn b u ω M := (hsecond u hu).initial
  have hsp : 40*(M+2) ≤ L+1 := by omega
  have hHm : 128*m ≤ 2*K₁*m := Nat.mul_le_mul_right _ (by omega)
  have hH : 80*(m+2) ≤ 2*K₁*m+1 := by omega
  have hwidth₃ := fun u (hu : u∈U) =>
    thirdStrips_exponential_fiber_width b α u hb' hspace hH htime₃ (hthird u hu)
  let D₁ := firstHigherMovingArcs b α hb' hM (isOpen_Ioo : IsOpen U) hwin hNR hErr₁
  let D₂ := secondHigherMovingArcs b α hb' hM hm hsp htime (isOpen_Ioo : IsOpen U) hwin hsecond hErr₂
  let D₃ := thirdHigherMovingArcs b α hb' hM hm hn hspace hH (isOpen_Ioo : IsOpen U) hwin hthird hwidth₃ hErr₂
  have hR₁ (u : ℝ) (hu : u∈U) : D₁.region u=firstHigherCritical b (α,a,u) M :=
    firstHigherMovingArcs_region b α hb' hM isOpen_Ioo hwin hNR hErr₁ hu
  have hR₂ (u : ℝ) (hu : u∈U) : D₂.region u=secondHigherCritical b (α,a,u) M m :=
    secondHigherMovingArcs_region b α hb' hM hm hsp htime isOpen_Ioo hwin hsecond hErr₂ hu
  have hR₃ (u : ℝ) (hu : u∈U) : D₃.region u=thirdHigherCritical b (α,a,u) M m n :=
    thirdHigherMovingArcs_region b α hb' hM hm hn hspace hH isOpen_Ioo hwin hthird hwidth₃ hErr₂ hu
  change T ≤ P at hTP
  change 128*F ≤ P at hPbig
  have hchoose (c : ℝ) (hcU : c∈U) :
      ∃ r, FifthReturnTimeBounds b M q K₄ r ∧
        ∀ u∈U, |u-c| < 2*e → FifthMixedSeedSeparation b (α,a,u) M m n q r := by
    have hOldSelf : thirdRegionSelfSeparation b (α,a,c) M m n (2*K₃*q) :=
      fun k hk hkq => (hD c hcU).2.2 k hk (hkq.trans hqu)
    obtain ⟨r₀,hr₀,hI₀,hI₁,hI₂,hI₃⟩ :=
      fifth_clean_windows_at b α c hb' (hwin hcU) hM hm hn hq hspace htime htime₃ hK₁ hK₂ hK₃ (P:ℤ)
        (hD c hcU).2.1 hOldSelf
    let r := r₀.toNat
    have hrcast : (r:ℤ)=r₀ := Int.toNat_of_nonneg ((Int.natCast_nonneg P).trans hr₀.1)
    have hrP : P≤r := by
      exact_mod_cast (show (P:ℤ)≤(r:ℤ) by rw [hrcast]; exact hr₀.1)
    have hrT : r≤P+T := by
      exact_mod_cast (show (r:ℤ)≤((P+T:ℕ):ℤ) by rw [hrcast,Nat.cast_add]; exact hr₀.2)
    have hr : q < r := by omega
    have hrF : 2*K₄*r ≤ T₅ := calc
      _ ≤ (2*K₄)*(2*P) := Nat.mul_le_mul_left _ (hrT.trans (by omega))
      _ = P*(4*K₄) := by ring
      _ ≤ _ := Nat.div_mul_le_self T₅ _
    refine ⟨r,⟨hr,hPbig.trans hrP,hrP,hrF⟩,?_⟩
    intro u huU hnear
    let p : Parameter := (α,a,u)
    have hnear₀ : |u-c|<1/(4*b) := by
      linarith only [hnear,heb,show 2*(1/(8*b))=1/(4*b) by ring]
    have hnear₁ : |u-c|≤w₁/8 := by linarith only [hnear,he₁]
    have hnear₂ : |u-c|≤w₂/8 := by linarith only [hnear,he₂]
    have hnear₃ : |u-c|≤w₃/8 := by linarith only [hnear,he₃]
    have h₃ := fourthHigherCritical_subset_third b p M m n q
    have h₂ := h₃.trans (thirdHigherCritical_subset_second b p M m n)
    have h₁ := h₂.trans (secondHigherCritical_subset_first b p M m)
    have h₀ := h₁.trans (firstHigherCritical_subset_initial b p M)
    constructor
    · apply mixedSeedGap_of_clean_window h₀ ω M (r:ℤ) (1/(2*b))
      intro k hk
      rw [hrcast] at hk
      exact initialCleanWindow_stable b hb' ω (hwin hcU) (hwin huU) hnear₀ k (hI₀ k hk)
    · apply mixedSeedGap_of_clean_window h₁ ω m (r:ℤ) w₁
      intro k hk
      rw [hrcast] at hk
      have hf := hI₁ k hk
      rw [←hR₁ c hcU] at hf
      have hg := D₁.cleanWindow_stable hw₁ subset_rfl (convex_Ioo _ _) huU hcU hnear₁ ω k hf
      rw [hR₁ u huU] at hg
      exact hg
    · apply mixedSeedGap_of_clean_window h₂ ω n (r:ℤ) w₂
      intro k hk
      rw [hrcast] at hk
      have hf := hI₂ k hk
      rw [←hR₂ c hcU] at hf
      have hg := D₂.cleanWindow_stable hw₂ subset_rfl (convex_Ioo _ _) huU hcU hnear₂ ω k hf
      rw [hR₂ u huU] at hg
      exact hg
    · apply mixedSeedGap_of_clean_window h₃ ω q (r:ℤ) w₃
      intro k hk
      rw [hrcast] at hk
      have hf := hI₃ k hk
      rw [←hR₃ c hcU] at hf
      have hg := D₃.cleanWindow_stable hw₃ subset_rfl (convex_Ioo _ _) huU hcU hnear₃ ω k hf
      rw [hR₃ u huU] at hg
      exact hg

  obtain ⟨r,hr,hmix⟩ := hchoose v hvU
  refine ⟨hb',m,n,q,r,v,hm,htime,hmN,hn,hnlow,hnu,hq,hqlow,hqu,
    hr.1,hr.2.1,hr.2.2.1,hr.2.2.2,he,isOpen_Ioo,hVμ,hVU.trans hUsub,?_,?_,?_⟩
  · intro u hu
    have huW := hVW hu
    have huU := hWU huW
    exact ⟨(hD u huU).2.1,(hD u huU).2.2,hSelf u huW,
      hmix u huU (abs_lt.mpr ⟨by linarith only [hu.1],by linarith only [hu.2]⟩)⟩
  · let good (r : ℕ) (u : ℝ) :=
      FifthReturnTimeBounds b M q K₄ r ∧ FifthMixedSeedSeparation b (α,a,u) M m n q r
    have hrob (c : ℝ) (hcW : c∈W) : ∃ r, ∀ u∈W, |u-c| ≤ e → good r u := by
      obtain ⟨r,hr,hmix⟩ := hchoose c (hWU hcW)
      exact ⟨r,fun u hu hnear => ⟨hr,hmix u (hWU hu) (lt_of_le_of_lt hnear (by linarith only [he]))⟩⟩
    obtain ⟨C,label,left,right,hC,hcard,hpieces,hp,hvalid,hμ⟩ := returnChoice_partition good
      (show v-2*ρ < v+2*ρ by linarith only [hρ]) he hrob
    have hcard' : (C:ℝ) ≤ 4*ρ/e+1 := by convert hcard using 1 <;> ring
    have hsubset (j : Fin C) : Ioo (left j) (right j)⊆W :=
      fun _ hu => ⟨(hpieces j).1.trans_lt hu.1,hu.2.trans_le (hpieces j).2.2.1⟩
    have hlen (j : Fin C) : right j-left j = 4*ρ/(C:ℝ) := by
      rw [(hpieces j).2.2.2.2,show v+2*ρ-(v-2*ρ)=4*ρ by ring]
    refine ⟨C,label,left,right,hC,hcard',fun j =>
      ⟨hsubset j,(hpieces j).2.1,(hpieces j).2.2.2.1,hlen j⟩,hp,hμ,?_⟩
    intro j u hu
    have huW := hsubset j hu
    have huU := hWU huW
    exact ⟨(hvalid j u hu).1,(hD u huU).2.1,(hD u huU).2.2,hSelf u huW,(hvalid j u hu).2⟩
  · refine ⟨s,hwin,?_⟩
    let δ := min e ρ
    let l := s-2*d+δ
    let f := s+2*d-δ
    let J := Ioo l f
    let w := secondBaseDiameter b q
    have hδ : 0 < δ := lt_min he hρ
    have hδρ : δ ≤ ρ := min_le_right _ _
    have hρd : ρ ≤ d/16 := min_le_left _ _
    have hdpos : 0 < d := by linarith only [hρ,hρd]
    have hlf : l < f := by dsimp only [l,f]; linarith only [hδρ,hρd,hdpos]
    have hJU : Icc l f⊆U := by
      intro u hu
      exact ⟨(by dsimp only [l]; linarith only [hδ] : s-2*d < l).trans_le hu.1,
        hu.2.trans_lt (by dsimp only [f]; linarith only [hδ])⟩
    let good (r : ℕ) (u : ℝ) :=
      FifthReturnTimeBounds b M q K₄ r ∧ FifthMixedSeedSeparation b (α,a,u) M m n q r
    have hrob (c : ℝ) (hcJ : c∈J) : ∃ r, ∀ u∈J, |u-c| ≤ δ → good r u := by
      obtain ⟨r,hr,hmix⟩ := hchoose c (hJU (Ioo_subset_Icc_self hcJ))
      refine ⟨r,fun u hu hnear => ⟨hr,hmix u (hJU (Ioo_subset_Icc_self hu)) ?_⟩⟩
      have hδe : δ ≤ e := min_le_left _ _
      linarith only [hnear,hδe,he]
    obtain ⟨_,hgap,_⟩ := fifthSelf_exclusion_budgets b σ hb' hσ (by omega) hmN hqlow hbD₀ hbB₀
    obtain ⟨C,keep,label,left,right,hC,hcard,hpieces,hpair,hsep,hvalid,hloss⟩ :=
      D₄.exclusion_partition_with_labels (by linarith only [initialVelocityMargin_pos]) (by norm_num)
        hlf hδ hJU hσ hα T₅ hgap good hrob
    have hcard' : (C:ℝ)≤(4*d-2*δ)/δ+1 := by convert hcard using 1; dsimp only [f,l]; ring
    have hsub (j : Fin C) : Ioo (left j) (right j)⊆J :=
      fun _ hu => ⟨(hpieces j).1.trans_lt hu.1,hu.2.trans_le (hpieces j).2.2.1⟩
    let kept := ⋃ j, if keep j then Ioo (left j) (right j) else ∅
    have hends : volume (U \ J) ≤ ENNReal.ofReal (2*δ) := by
      have hs' : U \ J ⊆ Ioc (s-2*d) l ∪ Ico f (s+2*d) := by
        intro x hx
        by_cases hxl : x≤l
        · exact Or.inl ⟨hx.1.1,hxl⟩
        · exact Or.inr ⟨le_of_not_gt (fun hxf => hx.2 ⟨lt_of_not_ge hxl,hxf⟩),hx.1.2⟩
      refine (measure_mono hs').trans ((measure_union_le _ _).trans_eq ?_)
      rw [Real.volume_Ioc,Real.volume_Ico,show l-(s-2*d)=δ by dsimp only [l]; ring,
        show s+2*d-f=δ by dsimp only [f]; ring,←ENNReal.ofReal_add hδ.le hδ.le]
      congr 1
      ring
    have hLost : U \ kept ⊆ (U \ J) ∪ (J \ kept) := by
      intro u hu
      by_cases hj : u∈J
      · exact Or.inr ⟨hj,hu.2⟩
      · exact Or.inl ⟨hu.1,hj⟩
    have hLoss : volume (U \ kept) ≤
        ENNReal.ofReal (2*δ)+ENNReal.ofReal (128*(T₅:ℝ)*(12*w+8*δ)/(initialVelocityMargin/2)) := by
      have hh := (measure_mono hLost).trans ((measure_union_le _ _).trans (add_le_add hends hloss))
      exact hh.trans_eq (by congr 2; ring)
    have hlen (j : Fin C) : right j-left j = (4*d-2*δ)/(C:ℝ) := by
      rw [(hpieces j).2.2.2.2,show f-l=4*d-2*δ by dsimp only [f,l]; ring]
    refine ⟨C,keep,label,left,right,hC,hcard',fun j =>
      ⟨(hsub j).trans (Ioo_subset_Icc_self.trans hJU),(hpieces j).2.1,(hpieces j).2.2.2.1,hlen j⟩,hpair,hLoss,?_⟩
    intro j hj u hu
    have huU := hJU (Ioo_subset_Icc_self (hsub j hu))
    have hsep' := hsep j hj u hu
    rw [(hD u huU).1] at hsep'
    exact ⟨(hvalid j u hu).1,(hD u huU).2.1,(hD u huU).2.2,hsep',(hvalid j u hu).2⟩


theorem concrete_fifth_with_fixed_seeds (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ K₃ K₄ : ℕ) (hM : 0 < M) (hspace : 80*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 64 ≤ K₂) (hK₃ : 64 ≤ K₃) (hK₄ : 0 < K₄) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n q r : ℕ) (v : ℝ),
        let e := fifthMixedCellRadius b M m n L
        let V := Ioo (v-2*e) (v+2*e)
        M < m ∧ 40*(M+2) ≤ m ∧ m ≤ firstNextReturnHorizon b M ∧ m < n ∧
        80*firstNextReturnHorizon b M ≤ n ∧ 2*K₂*n ≤ thirdSelfHorizon b M ∧ n < q ∧
        128*thirdSelfHorizon b M ≤ q ∧ 2*K₃*q ≤ fourthSelfHorizon b M ∧
        q < r ∧ 128*fourthSelfHorizon b M ≤ r ∧
        fifthSelfHorizon b M/(4*K₄) ≤ r ∧ 2*K₄*r ≤ fifthSelfHorizon b M ∧
        0 < e ∧ IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          FourthOverlapOrbitControl b p M m n q L (2*K₁*m) (2*K₂*n) ∧
          thirdRegionSelfSeparation b p M m n (fourthSelfHorizon b M) ∧
          (∀ k : ℕ, 0 < k → k ≤ fifthSelfHorizon b M →
            ∀ x∈fourthHigherCritical b p M m n q, ∀ y∈fourthHigherCritical b p M m n q,
              10*secondBaseDiameter b q < dist y (x+(k:ℤ) • (α:UnitAddCircle))) ∧
          FifthMixedSeedSeparation b p M m n q r := by
  obtain ⟨B,hB,h⟩ := concrete_fifth_with_branch_partition σ hσ M L K₁ K₂ K₃ K₄ hM hspace hK₁ hK₂ hK₃ hK₄
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb',m,n,q,r,v,hm,htime,hmN,hn,hnlow,hnu,hq,hqlow,hqu,hr,hrlow,hrP,hrF,
    he,hVo,hVμ,hVsub,hdata,_,_⟩ := h b hb α hα
  exact ⟨hb',m,n,q,r,v,hm,htime,hmN,hn,hnlow,hnu,hq,hqlow,hqu,hr,hrlow,hrP,hrF,
    he,hVo,hVμ,hVsub,hdata⟩

#print axioms fifthHigherCritical_subset_fourth
#print axioms concrete_fifth_with_fixed_seeds
#print axioms concrete_fifth_with_branch_partition

end
end AutonomousStrange.BaseProjective
