import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveQuantitativeSecondCell

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

/-- One fixed second return time and all its orbit estimates survive on
a cell with the explicit radius needed for the next exclusion. -/
theorem concrete_secondOrbit_surviving_cell (σ : ℝ) (hσ : 0 < σ)
    (M L K : ℕ) (hM : 0 < M) (hspace : 40*(M+2) ≤ L+1) (hK : 0 < K) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m : ℕ) (t : ℝ),
        let d := secondOrbitCellRadius b M L
        let U := Ioo (t-2*d) (t+2*d)
        M < m ∧ 40*(M+2) ≤ m ∧ 2*K*m ≤ firstNextReturnHorizon b M ∧
        firstNextReturnHorizon b M/(4*K) ≤ m ∧ U⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈U,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          (∀ n : ℕ, 0 < n → n ≤ L → ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ,
            30/b < dist y (x+(n:ℤ) • (α:UnitAddCircle))) ∧
          firstHigherSelfSeparation b p M (2*K*m) ∧
          secondSeedMixedSeparation b p M m ∧ SecondOverlapOrbitControl b p M m L := by
  have hL : 10*M+4 ≤ L := by omega
  have hML : M ≤ L := by omega
  obtain ⟨A,hA,hFirst⟩ := concrete_firstHigher_surviving_cell σ hσ M L hM hML
  let Q : ℕ := (40*(M+2)+9*M+5)*(4*K)
  let B := max A ((Q:ℝ)^2)
  refine ⟨B,hA.trans (le_max_left _ _),?_⟩
  intro b hb α hα
  have hbA : A ≤ b := (le_max_left _ _).trans hb
  have hb₀ : 0 < b := by linarith only [hA.trans hbA]
  have hQ : (Q:ℝ)^2 ≤ b := (le_max_right _ _).trans hb
  have hQ' : Q ≤ ⌊Real.sqrt b⌋₊ := Nat.le_floor ((Real.le_sqrt (by positivity) hb₀.le).mpr hQ)
  have hFloor : 1 ≤ ⌊Real.sqrt b⌋₊ := by
    have hQ₀ : 0 < Q := by unfold Q; positivity
    exact hQ₀.trans_le hQ'
  have hQN : Q ≤ firstNextReturnHorizon b M := hQ'.trans (by
    unfold firstNextReturnHorizon
    simpa only [pow_one] using (pow_le_pow_right₀ hFloor hM :
      (⌊Real.sqrt b⌋₊:ℕ)^1 ≤ (⌊Real.sqrt b⌋₊:ℕ)^M))
  obtain ⟨hb₂₄,t,hVsub,hVret⟩ := hFirst b hbA α hα
  let d₁ := firstHigherCellRadius b M L
  let V := Ioo (t-2*d₁) (t+2*d₁)
  let N := firstNextReturnHorizon b M
  let P := N/(4*K)
  have hd₁ : 0 < d₁ := firstHigherCellRadius_pos b hb₂₄ (by omega : 0 < L)
  have ht : t∈V := ⟨by linarith only [hd₁],by linarith only [hd₁]⟩
  have htwin : t∈initialTwistWindow := Ioo_subset_Icc_self (hVsub ht)
  have hP : 40*(M+2)+9*M+5 ≤ P := (Nat.le_div_iff_mul_le (by positivity : 0 < 4*K)).mpr hQN
  have hPN : P*(4*K) ≤ N := Nat.div_mul_le_self N _
  obtain ⟨m₀,hm₀,hclean⟩ := initialScale_exists_clean_return_window b t hb₂₄ htwin
    (α:UnitAddCircle) M (fun n hn hn' => (hVret t ht).1 n hn (hn'.trans hL)) (P:ℤ)
  let m := m₀.toNat
  have hmcast : (m:ℤ)=m₀ := Int.toNat_of_nonneg (by have h := hm₀.1; omega)
  have hmp : P ≤ m := by have h := hm₀.1; omega
  have hm : M < m := by omega
  have hmlarge : 40*(M+2) ≤ m := by omega
  have hmu : m ≤ P+8*M+4 := by have h := hm₀.2; omega
  have hmN : 2*K*m ≤ N := calc
    _ ≤ (2*K)*(2*P) := Nat.mul_le_mul_left _ (by omega)
    _ = P*(4*K) := by ring
    _ ≤ N := hPN
  let d := secondOrbitCellRadius b M L
  let U := Ioo (t-2*d) (t+2*d)
  have hd : d ≤ d₁ := min_le_left _ _
  have hdb : d ≤ 1/(16*b) := min_le_right _ _
  have hUV : U⊆V := fun u hu =>
    ⟨by linarith only [hu.1,hd],by linarith only [hu.2,hd]⟩
  refine ⟨hb₂₄,m,t,hm,hmlarge,hmN,hmp,hUV.trans hVsub,?_⟩
  intro u hu
  dsimp only
  let p : Parameter := (α,scaleAnisotropy b hb₀,u)
  have huw : u∈initialTwistWindow := Ioo_subset_Icc_self (hVsub (hUV hu))
  have hnear : |u-t|<1/(4*b) := by
    have ha : |u-t|<2*d := abs_lt.mpr
      ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
    have hdiff : 0 < 1/(16*b) := by positivity
    linarith only [ha,hdb,hdiff,show 1/(4*b)=4*(1/(16*b)) by ring]
  have hret := hVret u (hUV hu)
  have hI₁ : firstHigherSelfSeparation b p M (2*K*m) := fun n hn hn' =>
    hret.2 n hn (hn'.trans hmN)
  have hmix : secondSeedMixedSeparation b p M m := by
    apply firstHigher_seedDistances_of_clean_window b α u hb₂₄ M (m:ℤ) (1/(2*b))
    intro k hk
    rw [hmcast] at hk
    exact initialCleanWindow_stable b hb₂₄ (α:UnitAddCircle) htwin huw hnear k (hclean k hk)
  have hNR : initialNoShortReturn b u (α:UnitAddCircle) L := by
    intro n hn hn' x hx y hy he
    have hdist := hret.1 n hn hn' x hx y hy
    rw [he,dist_self] at hdist
    exact hdist.not_ge (by positivity)
  have hsep : firstHigherSelfSeparation b p M m := by
    intro n hn hn'
    have hkm : m ≤ 2*K*m := by
      conv_lhs => rw [← one_mul m]
      exact Nat.mul_le_mul_right _ (by omega)
    exact hI₁ n hn (hn'.trans hkm)
  have hL' : 2*M ≤ L := by omega
  have hF := secondForwardSeed_orbit_control b α u hb₂₄ huw hM hm hL' hNR hsep hmix
  have hB := secondBackwardSeed_orbit_control b α u hb₂₄ huw hM hm hL' hNR hsep hmix
  exact ⟨hret.1,hI₁,hmix,fun n hn hn' => hNR n hn (hn'.trans hML),hNR,
    secondOverlap_subset_firstOverlap b α u hb₂₄ huw hM hm hL' hNR hsep hmix,
    fun z hz => ⟨(hF z hz).1,(hF z hz).2.1⟩,
    fun z hz => ⟨(hB z hz).1,(hB z hz).2.1⟩,
    fun z hz => (hF z hz).2.2,fun z hz => (hB z hz).2.2⟩

#print axioms concrete_secondOrbit_surviving_cell

end
end AutonomousStrange.BaseProjective
