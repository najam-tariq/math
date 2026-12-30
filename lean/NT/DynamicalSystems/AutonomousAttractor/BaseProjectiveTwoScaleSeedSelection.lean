import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveInitialCrossHorizon

namespace AutonomousStrange.BaseProjective

open Set MeasureTheory
noncomputable section

/-- A point in an initial component at one twist has a comparison
point at the other twist. The simple diameter estimate loses two
widths; the anchors themselves are Lipschitz with constant one. -/
private theorem initialCritical_exists_comparison_point (b : ℝ) (hb : 24 ≤ b)
    {u t : ℝ} (hu : u∈initialTwistWindow) (ht : t∈initialTwistWindow)
    {x : UnitAddCircle} (hx : x∈firstCritical b u) :
    ∃ y∈firstCritical b t, dist x y ≤ 6/b+|u-t| := by
  rw [firstCritical_four_arcs b u hb hu] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have hδ := initialBandRadius_pos_le hb
  obtain ⟨y,hy⟩ := (initialArc_nonempty_open_connected hδ.1 hδ.2 ht i).1
  have hy' : y∈firstCritical b t := by
    rw [firstCritical_four_arcs b t hb ht]
    exact mem_iUnion.mpr ⟨i,hy⟩
  have h₁ := initialArc_dist_anchor_le b u hb hu i hi
  have h₂ := initialArc_dist_anchor_le b t hb ht i hy
  have h₃ := initialAnchor_dist_twist_le b hb hu ht i
  have hh := dist_triangle x (initialAnchor b u i) y
  have hh' := dist_triangle (initialAnchor b u i) (initialAnchor b t i) y
  have h₂' : dist (initialAnchor b t i) y ≤ 3/b := by
    simpa only [dist_comm] using h₂
  refine ⟨y,hy',?_⟩
  rw [show 6/b+|u-t|=3/b+|u-t|+3/b by ring]
  linarith only [h₁,h₂',h₃,hh,hh']

/-- The clean window at its center stays clean on a whole twist
neighborhood, with a smaller positive distance bound. -/
theorem initialCleanWindow_stable (b : ℝ) (hb : 24 ≤ b) (ω : UnitAddCircle)
    {t u : ℝ} (ht : t∈initialTwistWindow) (hu : u∈initialTwistWindow)
    (hnear : |u-t|<1/(4*b)) (k : ℤ)
    (hclean : ∀ x∈firstCritical b t, ∀ y∈firstCritical b t, 13/b < dist y (x+k • ω)) :
    ∀ x∈firstCritical b u, ∀ y∈firstCritical b u, 1/(2*b) < dist y (x+k • ω) := by
  intro x hx y hy
  obtain ⟨x₀,hx₀,hx'⟩ := initialCritical_exists_comparison_point b hb hu ht hx
  obtain ⟨y₀,hy₀,hy'⟩ := initialCritical_exists_comparison_point b hb hu ht hy
  have hy'' : dist y₀ y ≤ 6/b+|u-t| := by rwa [dist_comm]
  have hx'' : dist (x+k • ω) (x₀+k • ω) ≤ 6/b+|u-t| := by rwa [dist_add_right]
  have h₁ := dist_triangle y₀ y (x₀+k • ω)
  have h₂ := dist_triangle y (x+k • ω) (x₀+k • ω)
  have h₃ := hclean x₀ hx₀ y₀ hy₀
  have hs : 1/(2*b)+2*(6/b+1/(4*b))=13/b := by ring
  linarith only [hx'',hy'',h₁,h₂,h₃,hnear,hs]

/-- A single second return time works on an open positive-measure
twist neighborhood. The actual first two critical regions meet both
the two finite self-separations and the mixed separation from the
old translates, with a prescribed factor K at the next self scale. -/
theorem concrete_two_scale_with_fixed_seeds (σ : ℝ) (hσ : 0 < σ)
    (M L K : ℕ) (hM : 0 < M) (hL : 10*M+4 ≤ L) (hK : 0 < K) :
    ∃ B : ℝ, 24 ≤ B ∧ ∀ b ≥ B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb : 24 ≤ b) (m : ℕ) (V : Set ℝ),
        M < m ∧ 2*K*m ≤ firstNextReturnHorizon b M ∧
          firstNextReturnHorizon b M/(4*K) ≤ m ∧
          m ≤ firstNextReturnHorizon b M/(4*K)+8*M+4 ∧ IsOpen V ∧ 0 < volume V ∧ V⊆Ioo (1/8) (3/8) ∧
        ∀ τ∈V,
          let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
          let ω := (α:UnitAddCircle)
          (∀ n : ℕ, 0 < n → n ≤ L →
            ∀ x∈firstCritical b τ, ∀ y∈firstCritical b τ, 30/b < dist y (x+(n:ℤ) • ω)) ∧
          (∀ n : ℕ, 0 < n → n ≤ 2*K*m →
            ∀ x∈firstHigherCritical b p M, ∀ y∈firstHigherCritical b p M,
              10*firstHigherWidth b M < dist y (x+(n:ℤ) • ω)) ∧
          ∀ k∈Icc (1-(M:ℤ)) ((M:ℤ)+1),
            ∀ x∈firstHigherCritical b p M, ∀ y∈firstCritical b τ,
              1/(2*b) < dist (y+k • ω) (x+((m:ℤ)+1) • ω) ∧
              1/(2*b) < dist (y+k • ω) (x+(1-(m:ℤ)) • ω) := by
  have hML : M ≤ L := by omega
  obtain ⟨A,hA,hTwo⟩ := concrete_two_scale_positive_measure σ hσ M L hM hML
  let Q : ℕ := 4*K*(9*M+5)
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
  have hQN : Q ≤ firstNextReturnHorizon b M :=
    hQ'.trans (by
      unfold firstNextReturnHorizon
      simpa only [pow_one] using (pow_le_pow_right₀ hFloor hM :
        (⌊Real.sqrt b⌋₊:ℕ)^1 ≤ (⌊Real.sqrt b⌋₊:ℕ)^M))
  obtain ⟨hb₂₄,U,hUo,hUv,hUsub,hUret⟩ := hTwo b hbA α hα
  have hUne : U.Nonempty := (hUo.measure_pos_iff volume).mp hUv
  obtain ⟨t,ht⟩ := hUne
  have htwin : t∈initialTwistWindow := Ioo_subset_Icc_self (hUsub ht)
  let N := firstNextReturnHorizon b M
  let P := N/(4*K)
  have hP : 9*M+5 ≤ P := (Nat.le_div_iff_mul_le (by positivity : 0 < 4*K)).mpr (by
    change (9*M+5)*(4*K) ≤ N
    rw [mul_comm]
    exact hQN)
  have hPN : P*(4*K) ≤ N := Nat.div_mul_le_self N _
  obtain ⟨m₀,hm₀,hclean⟩ := initialScale_exists_clean_return_window b t hb₂₄ htwin
    (α:UnitAddCircle) M (fun n hn hn' => (hUret t ht).1 n hn (hn'.trans hL)) (P:ℤ)
  let m := m₀.toNat
  have hmcast : (m:ℤ)=m₀ := Int.toNat_of_nonneg
    (by have h := hm₀.1; omega)
  have hmp : P ≤ m := by have h := hm₀.1; omega
  have hm : M < m := by omega
  have hmu : m ≤ P+8*M+4 := by have h := hm₀.2; omega
  have hmN : 2*K*m ≤ N := calc
    _ ≤ (2*K)*(2*P) := Nat.mul_le_mul_left _ (by omega)
    _ = P*(4*K) := by ring
    _ ≤ N := hPN
  let d : ℝ := 1/(4*b)
  let V := U ∩ Ioo (t-d) (t+d)
  have hd : 0 < d := by unfold d; positivity
  have hVo : IsOpen V := hUo.inter isOpen_Ioo
  have htV : t∈V := ⟨ht,by constructor <;> linarith only [hd]⟩
  have hVv : 0 < volume V := hVo.measure_pos volume ⟨t,htV⟩
  refine ⟨hb₂₄,m,V,hm,hmN,hmp,hmu,hVo,hVv,fun _ hu => hUsub hu.1,?_⟩
  intro u hu
  have h := hUret u hu.1
  refine ⟨h.1,fun n hn hn' => h.2 n hn (hn'.trans hmN),?_⟩
  have huwin : u∈initialTwistWindow := Ioo_subset_Icc_self (hUsub hu.1)
  have hnear : |u-t|<d := abs_lt.mpr
    ⟨by linarith only [hu.2.1],by linarith only [hu.2.2]⟩
  apply firstHigher_seedDistances_of_clean_window b α u hb₂₄ M (m:ℤ) (1/(2*b))
  intro k hk
  rw [hmcast] at hk
  exact initialCleanWindow_stable b hb₂₄ (α:UnitAddCircle) htwin huwin hnear k (hclean k hk)

#print axioms initialCleanWindow_stable
#print axioms concrete_two_scale_with_fixed_seeds

end
end AutonomousStrange.BaseProjective
