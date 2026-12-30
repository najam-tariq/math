import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveBandLimitDensity
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveTimeReversal

namespace AutonomousStrange.BaseProjective

open Set Function MeasureTheory
open scoped Topology ENNReal
noncomputable section

private theorem closed_eq_univ_of_dense_iterates {Y : Type*} [TopologicalSpace Y] {F : Y→Y}
    {K : Set Y} (hK : IsClosed K) (hF : MapsTo F K K) {z : Y} (hz : z∈K)
    (hd : DenseRange fun k : ℕ => (F^[k]) z) : K=univ := by
  have hIncl : range (fun k : ℕ => (F^[k]) z)⊆K := by
    rintro _ ⟨k,rfl⟩
    exact (hF.iterate k) hz
  have hC := closure_minimal hIncl hK
  rw [hd.closure_range] at hC
  exact univ_subset_iff.1 hC

private theorem projective_invariant_core (p : Parameter) {K : Set Torus}
    (hK : IsClosed K) (hNon : K.Nonempty) (hF : MapsTo (baseReturn p) K K) :
    ∃ C : Set Torus, C⊆K ∧ C.Nonempty ∧ IsClosed C ∧
      MapsTo (baseReturn p) C C ∧ MapsTo (baseReturn p).symm C C := by
  let F := baseReturn p
  let L (n : ℕ) : Set Torus := (F^[n]) '' K
  let C := ⋂ n,L n
  have hLs (n : ℕ) : IsCompact (L n) := hK.isCompact.image (F.continuous.iterate n)
  have hNest (n : ℕ) : L (n+1)⊆L n := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨F x,hF hx,(iterate_succ_apply F n x).symm⟩
  have hPos : C.Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed L hNest
      (fun _ => hNon.image _) (hLs 0) (fun n => (hLs n).isClosed)
  have hSub : C⊆K := by
    intro x hx
    obtain ⟨y,hy,he⟩ := mem_iInter.mp hx 0
    exact he ▸ hy
  refine ⟨C,hSub,hPos,isClosed_iInter fun n => (hLs n).isClosed,?_,?_⟩
  · intro z hz
    apply mem_iInter.2
    intro n
    cases n with
    | zero => exact ⟨F z,hF (hSub hz),rfl⟩
    | succ n =>
      obtain ⟨x,hx,he⟩ := mem_iInter.mp hz n
      exact ⟨x,hx,by rw [iterate_succ_apply',he]⟩
  · intro z hz
    apply mem_iInter.2
    intro n
    obtain ⟨x,hx,he⟩ := mem_iInter.mp hz (n+1)
    refine ⟨x,hx,?_⟩
    rw [iterate_succ_apply'] at he
    rw [←he,F.symm_apply_apply]

private theorem projective_core_meets_fiber (p : Parameter) (hα : Irrational p.1)
    {C : Set Torus} (hC : IsClosed C) (hC₀ : C.Nonempty) (hC₁ : MapsTo (baseReturn p) C C)
    (θ : UnitAddCircle) : ∃ x : UnitAddCircle, (θ,x)∈C := by
  obtain ⟨z,hz⟩ := hC₀
  have he : IsClosed (Prod.fst '' C) := (hC.isCompact.image continuous_fst).isClosed
  have hSub : range (phaseOrbit p z.1)⊆Prod.fst '' C := by
    rintro _ ⟨k,rfl⟩
    exact ⟨((baseReturn p)^[k]) z,(hC₁.iterate k) hz,baseReturn_first_iterate p z k⟩
  have hθ := closure_minimal hSub he (denseRange_forward_base p hα z.1 θ)
  obtain ⟨w,hw,heq⟩ := hθ
  exact ⟨w.2,by simpa only [←heq,Prod.mk.eta] using hw⟩

private theorem large_base_meets_its_reverse (α : ℝ) {G : Set UnitAddCircle}
    (hG : MeasurableSet G) (hVol : ENNReal.ofReal (63/64:ℝ)≤volume G) :
    ∃ θ∈G, baseReversor α θ∈G := by
  have hPhi := baseReversor_measurePreserving α
  have hSmall : volume Gᶜ≤ENNReal.ofReal (1/64:ℝ) := by
    rw [measure_compl hG (measure_ne_top _ _),UnitAddCircle.measure_univ]
    refine (tsub_le_tsub_left hVol 1).trans_eq ?_
    rw [←ENNReal.ofReal_one,←ENNReal.ofReal_sub 1 (by norm_num)]
    congr 1
    norm_num
  by_contra h
  have hC : Gᶜ∪baseReversor α ⁻¹' Gᶜ=univ := by
    apply eq_univ_of_forall
    intro θ
    by_cases hθ : θ∈G
    · exact Or.inr (show baseReversor α θ∉G from fun hy => h ⟨θ,hθ,hy⟩)
    · exact Or.inl hθ
  have hSum := measure_union_le (μ := (volume : Measure UnitAddCircle)) Gᶜ (baseReversor α ⁻¹' Gᶜ)
  rw [hC,UnitAddCircle.measure_univ,hPhi.measure_preimage hG.compl.nullMeasurableSet] at hSum
  have hh : (1:ℝ≥0∞)≤ENNReal.ofReal (1/32:ℝ) := hSum.trans
    ((add_le_add hSmall hSmall).trans_eq (by rw [←ENNReal.ofReal_add (by norm_num) (by norm_num)]; congr 1; norm_num))
  have hn : ENNReal.ofReal (1/32:ℝ)<1 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).2 (by norm_num) |>.trans_eq ENNReal.ofReal_one
  exact hn.not_ge hh

/-- Time reversal upgrades the dense clean starts to minimality.
Any proper compact invariant core meets the common clean base
of the map and its reverse. Its fiber there would have to belong
to both disjoint expanding bands. -/
theorem forwardMinimal_of_large_dense_base (b α τ : ℝ) (hb₀ : 0<b) (hb : 24≤b)
    (hα : Irrational α) {G : Set UnitAddCircle} (hG : MeasurableSet G)
    (hVol : ENNReal.ofReal (63/64:ℝ)≤volume G) :
    let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
    (∀ θ∈G, ∀ x∉firstExpanding b, DenseRange (fun k : ℕ => ((baseReturn p)^[k]) (θ,x))) →
    ForwardMinimal (baseReturn p : Torus→Torus) := by
  dsimp only
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  let F := baseReturn p
  let R := projectiveReversor p
  intro hDense z
  by_contra hn
  let K := closure (range fun k : ℕ => (F^[k]) z)
  have hK := ClockMinimalSet.closure_range_iterate (F : Torus→Torus) F.continuous z
  obtain ⟨C,hCK,hC₀,hC,hF,hB⟩ := projective_invariant_core p hK.2.1 hK.1 hK.2.2
  have hProper : C≠univ := by
    intro he
    rw [he] at hCK
    apply hn
    intro x
    exact hCK (mem_univ x)
  obtain ⟨θ,hθ,hRev⟩ := large_base_meets_its_reverse α hG hVol
  obtain ⟨x,hx⟩ := projective_core_meets_fiber p hα hC hC₀ hF θ
  have hxE : x∈firstExpanding b := by
    by_contra h
    exact hProper (closed_eq_univ_of_dense_iterates hC hF hx (hDense θ hθ x h))
  let C' := R ⁻¹' C
  have hC' : IsClosed C' := hC.preimage (projectiveReversor_continuous p)
  have hF' : MapsTo F C' C' := by
    intro w hw
    change projectiveReversor p (baseReturn p w)∈C
    rw [projectiveReversor_baseReturn p w]
    exact hB hw
  have hProper' : C'≠univ := by
    intro he
    apply hProper
    apply eq_univ_of_forall
    intro w
    have hw : R w∈C' := he.symm ▸ mem_univ _
    change projectiveReversor p (projectiveReversor p w)∈C at hw
    rwa [projectiveReversor_involutive p w] at hw
  have hrx : R (θ,x)∈C' := by
    change projectiveReversor p (projectiveReversor p (θ,x))∈C
    rwa [projectiveReversor_involutive p (θ,x)]
  have hRevE : fiberReversor p.2.1 x∈firstExpanding b := by
    by_contra h
    exact hProper' (closed_eq_univ_of_dense_iterates hC' hF' hrx
      (hDense (baseReversor α θ) hRev (fiberReversor p.2.1 x) h))
  exact fiberReversor_expanding_disjoint b hb₀ hb hxE hRevE

theorem concrete_positive_exponent_minimal_twists (σ : ℝ) (hσ : 0<σ)
    (M L : ℕ) (hM : 0<M) (hL : 512*(M+2)≤L+1) :
    ∃ B : ℝ, 256≤B ∧ ∀ b≥B, ∀ α : ℝ, (α:UnitAddCircle)∈BaseDiophantine.good σ →
      ∃ (hb₀ : 0<b) (T : Set ℝ), MeasurableSet T ∧ 0<volume T ∧ T⊆initialTwistWindow ∧
        ∀ τ∈T, let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
          ForwardMinimal (baseReturn p : Torus→Torus) ∧ 0<averagedPlaneExponent p := by
  obtain ⟨B,hB,h⟩ := concrete_large_dense_base σ hσ M L hM hL
  refine ⟨B,hB,?_⟩
  intro b hb α hα
  obtain ⟨hb₀,T,hMeas,hPos,hWin,hDense⟩ := h b hb α hα
  have hb' : 24≤b := by linarith only [hB,hb]
  have hb₁ : 1<b := by linarith only [hb']
  refine ⟨hb₀,T,hMeas,hPos,hWin,?_⟩
  intro τ hτ
  obtain ⟨hExp,G,hG,hVol,hD⟩ := hDense τ hτ
  exact ⟨forwardMinimal_of_large_dense_base b α τ hb₀ hb'
    (BaseDiophantine.irrational_of_mem_good hσ hα) hG hVol hD,
    (div_pos (Real.log_pos hb₁) (by norm_num)).trans_le hExp⟩

#print axioms forwardMinimal_of_large_dense_base
#print axioms concrete_positive_exponent_minimal_twists

end
end AutonomousStrange.BaseProjective
