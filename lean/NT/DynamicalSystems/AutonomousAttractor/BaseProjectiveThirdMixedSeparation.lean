import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveThirdCleanWindows

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

/-- The literal third pre-collision overlap, based on the actual second region. -/
def thirdOverlap (b : ℝ) (p : Parameter) (M m n : ℕ) : Set Torus :=
  criticalOverlap b p (secondHigherCritical b p M m) n

def thirdHigherCritical (b : ℝ) (p : Parameter) (M m n : ℕ) : Set UnitAddCircle :=
  interior (Prod.fst '' thirdOverlap b p M m n)

theorem thirdHigherCritical_subset_second (b : ℝ) (p : Parameter) (M m n : ℕ) :
    thirdHigherCritical b p M m n ⊆ secondHigherCritical b p M m := by
  intro θ hθ
  obtain ⟨z,hz,rfl⟩ := interior_subset hθ
  exact criticalOverlap_phase_mem b p _ n hz

/-- Compare with interior points of the old level close to its left
anchors. This preserves a strict positive mixed margin without paying
a full width at both ends of each comparison. -/
theorem MovingArcs.cleanWindow_stable {U : Set ℝ} {W η : ℝ} (D : MovingArcs U W η 2)
    (hW : 0 < W) {K : Set ℝ} (hKU : K⊆U) (hk : Convex ℝ K)
    {u t : ℝ} (hu : u∈K) (ht : t∈K) (hnear : |u-t| ≤ W/8)
    (ω : UnitAddCircle) (n : ℤ)
    (hclean : ∀ x∈D.region t, ∀ y∈D.region t, 4*W < dist y (x+n • ω)) :
    ∀ x∈D.region u, ∀ y∈D.region u, W < dist y (x+n • ω) := by
  intro x hx y hy
  obtain ⟨x₀,hx₀,hx'⟩ := D.exists_comparison_point hKU hk hu ht (show 0 < W/4 by positivity) hx
  obtain ⟨y₀,hy₀,hy'⟩ := D.exists_comparison_point hKU hk hu ht (show 0 < W/4 by positivity) hy
  have hy'' : dist y₀ y ≤ W+2*|u-t|+W/4 := by rwa [dist_comm]
  have hx'' : dist (x+n • ω) (x₀+n • ω) ≤ W+2*|u-t|+W/4 := by rwa [dist_add_right]
  have h₁ := dist_triangle y₀ y (x₀+n • ω)
  have h₂ := dist_triangle y (x+n • ω) (x₀+n • ω)
  have h₃ := hclean x₀ hx₀ y₀ hy₀
  linarith only [hy'',hx'',h₁,h₂,h₃,hnear]

def thirdMixedCellRadius (b : ℝ) (M L : ℕ) : ℝ :=
  min (thirdSelfCellRadius b M L/2) (min (1/(8*b)) (firstHigherWidth b M/16))

/-- Sufficient room for the common candidate block below the known
third self-separation horizon. -/
private theorem third_candidate_block_room (b : ℝ) (hb : 24 ≤ b) (M m K : ℕ)
    (hK : 0 < K) (hm : m ≤ firstNextReturnHorizon b M)
    (hN : 256*K ≤ firstNextReturnHorizon b M) :
    thirdCandidateSpan m ≤ thirdSelfHorizon b M/(4*K) := by
  let N := firstNextReturnHorizon b M
  have hN₁ : 1 ≤ N := (by
    show (0:ℕ) < N
    exact (pow_pos (by decide : (0:ℕ) < 4) _).trans_le (firstNextReturnHorizon_bounds b hb M).1)
  have hspan : thirdCandidateSpan m ≤ 64*N := by unfold thirdCandidateSpan; omega
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4*K)).mpr
  calc
    _ ≤ (64*N)*(4*K) := Nat.mul_le_mul_right _ hspan
    _ = (256*K)*N := by ring
    _ ≤ N*N := Nat.mul_le_mul_right _ hN
    _ = _ := by unfold thirdSelfHorizon N; rw [pow_two]

/-- One fixed third return time works throughout a concrete open cell.
All earlier separations persist; the two third seed phase shifts avoid
both old forbidden windows. -/
theorem concrete_third_with_fixed_seeds (σ : ℝ) (hσ : 0 < σ)
    (M L K₁ K₂ : ℕ) (hM : 0 < M) (hspace : 40*(M+2) ≤ L+1)
    (hK₁ : 64 ≤ K₁) (hK₂ : 0 < K₂) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m n : ℕ) (t : ℝ),
        let d := thirdMixedCellRadius b M L
        let V := Ioo (t-2*d) (t+2*d)
        M < m ∧ 40*(M+2) ≤ m ∧ m ≤ firstNextReturnHorizon b M ∧
        m < n ∧ 2*K₂*n ≤ thirdSelfHorizon b M ∧
        thirdSelfHorizon b M/(4*K₂) ≤ n ∧
        0 < d ∧ IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          let ω := (α:UnitAddCircle)
          (∀ q : ℕ, 0 < q → q ≤ L → ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ,
            30/b < dist y (x+(q:ℤ) • ω)) ∧
          firstHigherSelfSeparation b p M (2*K₁*m) ∧
          secondSeedMixedSeparation b p M m ∧ SecondOverlapOrbitControl b p M m L ∧
          (∀ q : ℕ, 0 < q → q ≤ 2*K₂*n →
            ∀ x∈secondHigherCritical b p M m, ∀ y∈secondHigherCritical b p M m,
              10*secondBaseDiameter b m < dist y (x+(q:ℤ) • ω)) ∧
          mixedSeedGap (secondHigherCritical b p M m) (firstCritical b τ) ω M n (1/(2*b)) ∧
          mixedSeedGap (secondHigherCritical b p M m) (firstHigherCritical b p M) ω m n
            (firstHigherWidth b M) := by
  have hK₁' : 0 < K₁ := by omega
  obtain ⟨A,hA,h⟩ := concrete_third_self_separation σ hσ M L K₁ hM hspace hK₁'
  let Q : ℕ := 256*K₂
  let E := (1280/Real.pi)/initialVelocityMargin
  let B := max A (max ((Q:ℝ)^2) E)
  refine ⟨B,hA.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  have hbA : A ≤ b := (le_max_left _ _).trans hb
  have hbQ : (Q:ℝ)^2 ≤ b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hbE : E ≤ b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  have hb₀ : 0 < b := by linarith only [hA.trans hbA]
  have hQf : Q ≤ ⌊Real.sqrt b⌋₊ := Nat.le_floor ((Real.le_sqrt (by positivity) hb₀.le).mpr hbQ)
  have hFloor : 1 ≤ ⌊Real.sqrt b⌋₊ := by
    have hQ₀ : 0 < Q := by unfold Q; positivity
    exact hQ₀.trans_le hQf
  have hQN : Q ≤ firstNextReturnHorizon b M := hQf.trans (by
    unfold firstNextReturnHorizon
    simpa only [pow_one] using (pow_le_pow_right₀ hFloor hM :
      (⌊Real.sqrt b⌋₊:ℕ)^1 ≤ (⌊Real.sqrt b⌋₊:ℕ)^M))
  obtain ⟨hb',m,t,hm,htime,hmN,hρ,hUsub,hUsep⟩ := h b hbA α hα
  let ρ := thirdSelfCellRadius b M L
  let U := Ioo (t-2*ρ) (t+2*ρ)
  let d := thirdMixedCellRadius b M L
  let V := Ioo (t-2*d) (t+2*d)
  let w := firstHigherWidth b M
  let H := thirdSelfHorizon b M
  let P := H/(4*K₂)
  let T := thirdCandidateSpan m
  let a := scaleAnisotropy b hb₀
  let ω := (α:UnitAddCircle)
  have hmN' : m ≤ firstNextReturnHorizon b M := (show m ≤ 2*K₁*m from by
    conv_lhs => rw [← one_mul m]
    exact Nat.mul_le_mul_right _ (by omega)).trans hmN
  have hTP : T ≤ P := third_candidate_block_room b hb' M m K₂ hK₂ hmN' hQN
  have hPH : P*(4*K₂) ≤ H := Nat.div_mul_le_self H _
  have ht : t∈U := ⟨by linarith only [hρ],by linarith only [hρ]⟩
  have htwin : t∈initialTwistWindow := Ioo_subset_Icc_self (hUsub ht)
  have htsep := hUsep t ht
  obtain ⟨n₀,hn₀,hJ₀,hJ₁⟩ :=
    third_clean_windows_at b α t hb' htwin hM hspace htime hK₁ htsep.1 (P:ℤ) htsep.2.1
  let n := n₀.toNat
  have hncast : (n:ℤ)=n₀ := Int.toNat_of_nonneg (by have h := hn₀.1; omega)
  have hnp : P ≤ n := by have h := hn₀.1; omega
  have hnt : n ≤ P+T := by have h := hn₀.2; omega
  have hn : m < n := by unfold T thirdCandidateSpan at hTP; omega
  have hnH : 2*K₂*n ≤ H := calc
    _ ≤ (2*K₂)*(2*P) := Nat.mul_le_mul_left _ (by omega)
    _ = P*(4*K₂) := by ring
    _ ≤ _ := hPH
  have hw : 0 < w := firstHigherWidth_pos b hb₀ M
  have hd : 0 < d := lt_min (div_pos hρ (by norm_num))
    (lt_min (by positivity) (div_pos hw (by norm_num)))
  have hdρ : d ≤ ρ/2 := min_le_left _ _
  have hdb : d ≤ 1/(8*b) := (min_le_right _ _).trans (min_le_left _ _)
  have hdw : d ≤ w/16 := (min_le_right _ _).trans (min_le_right _ _)
  have hVU : V⊆U := fun τ hτ => ⟨by linarith only [hτ.1,hdρ,hρ],by linarith only [hτ.2,hdρ,hρ]⟩
  have hwin : U⊆initialTwistWindow := fun _ hu => Ioo_subset_Icc_self (hUsub hu)
  have hErr : 2*firstHigherVelocityError b ≤ initialVelocityMargin/2 :=
    velocityError_halved_gap b 320 hb' (by norm_num) (by norm_num at hbE ⊢; exact hbE)
  have hNR (τ : ℝ) (hτ : τ∈U) : initialNoShortReturn b τ (α:UnitAddCircle) M :=
    ((hUsep τ hτ).2.2.2.1).initial
  let D := firstHigherMovingArcs b α hb' hM (isOpen_Ioo : IsOpen U) hwin hNR hErr
  have hregion (u : ℝ) (hu : u∈U) : D.region u=firstHigherCritical b (α,a,u) M :=
    firstHigherMovingArcs_region b α hb' hM isOpen_Ioo hwin hNR hErr hu
  have hVv : 0 < volume V := isOpen_Ioo.measure_pos volume
    ⟨t,⟨by linarith only [hd],by linarith only [hd]⟩⟩
  refine ⟨hb',m,n,t,hm,htime,hmN',hn,hnH,hnp,hd,isOpen_Ioo,hVv,
    hVU.trans hUsub,?_⟩
  intro u hu
  dsimp only
  let p : Parameter := (α,a,u)
  have huU := hVU hu
  have huw := hwin huU
  have hraw := hUsep u huU
  have hnear : |u-t|<2*d := abs_lt.mpr ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  have hnear₀ : |u-t|<1/(4*b) := by
    linarith only [hnear,hdb,show 2*(1/(8*b))=1/(4*b) by ring]
  have hnear₁ : |u-t| ≤ w/8 := by linarith only [hnear,hdw]
  have hI₂I₁ := secondHigherCritical_subset_first b p M m
  have hI₂I₀ : secondHigherCritical b p M m⊆firstCritical b u :=
    hI₂I₁.trans (firstHigherCritical_subset_initial b p M)
  refine ⟨hraw.1,hraw.2.1,hraw.2.2.1,hraw.2.2.2.1,
    (fun q hq hqN => hraw.2.2.2.2 q hq (hqN.trans hnH)),?_,?_⟩
  · apply mixedSeedGap_of_clean_window hI₂I₀ ω M (n:ℤ) (1/(2*b))
    intro k hk
    rw [hncast] at hk
    exact initialCleanWindow_stable b hb' ω htwin huw hnear₀ k (hJ₀ k hk)
  · apply mixedSeedGap_of_clean_window hI₂I₁ ω m (n:ℤ) w
    intro k hk
    rw [hncast] at hk
    have hf := hJ₁ k hk
    rw [←hregion t ht] at hf
    have he := D.cleanWindow_stable hw subset_rfl (convex_Ioo _ _) huU ht hnear₁ ω k hf
    rw [hregion u huU] at he
    exact he

#print axioms thirdHigherCritical_subset_second
#print axioms MovingArcs.cleanWindow_stable
#print axioms concrete_third_with_fixed_seeds

end
end AutonomousStrange.BaseProjective
