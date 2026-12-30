import NT.DynamicalSystems.BasinCrisis.JointPlaqueMixtures
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.CondDistrib

namespace BasinCrisis

open Filter Function Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Measure comparison for two composition products with the
same marginal implies comparison of their kernels almost
everywhere. The scalar bounds need not be one. -/
theorem ae_kernel_sandwich_of_compProd {Y Z : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace.CountableOrCountablyGenerated Y Z]
    (base : Measure Y) [IsFiniteMeasure base] (κ η : Kernel Y Z)
    [IsFiniteKernel κ] [IsFiniteKernel η] (c C : ℝ≥0∞)
    (hl : c • (base ⊗ₘ η)≤base ⊗ₘ κ) (hu : base ⊗ₘ κ≤C • (base ⊗ₘ η)) :
    ∀ᵐ y ∂base, c • η y≤κ y ∧ κ y≤C • η y := by
  have hAC : base ⊗ₘ κ ≪ base ⊗ₘ η :=
    (Measure.absolutelyContinuous_of_le hu).trans Measure.smul_absolutelyContinuous
  have h_ac : ∀ᵐ y ∂base, κ y ≪ η y := hAC.kernel_of_compProd
  have hκ_eq : ∀ᵐ y ∂base, κ y = η.withDensity (κ.rnDeriv η) y := by
    filter_upwards [h_ac] with y hy using (Kernel.withDensity_rnDeriv_eq hy).symm
  have heq : base ⊗ₘ κ=(base ⊗ₘ η).withDensity (fun p => κ.rnDeriv η p.1 p.2) := by
    rw [Measure.compProd_congr hκ_eq,Measure.compProd_withDensity]
    fun_prop
  have hu' : (fun p : Y×Z => κ.rnDeriv η p.1 p.2) ≤ᵐ[base ⊗ₘ η] fun _ => C := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (by fun_prop) fun S hS _ => ?_
    rw [← withDensity_apply _ hS,←heq,lintegral_const,Measure.restrict_apply .univ,univ_inter]
    have ht := Measure.le_iff.mp hu S hS
    rwa [Measure.smul_apply,smul_eq_mul] at ht
  have hl' : (fun _ : Y×Z => c) ≤ᵐ[base ⊗ₘ η] fun p => κ.rnDeriv η p.1 p.2 := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun S hS _ => ?_
    calc
      _ = (c • (base ⊗ₘ η)) S := by
        rw [lintegral_const,Measure.restrict_apply .univ,univ_inter,Measure.smul_apply,smul_eq_mul]
      _ ≤ (base ⊗ₘ κ) S := Measure.le_iff.mp hl S hS
      _ = _ := by rw [heq,withDensity_apply _ hS]
  filter_upwards [hκ_eq,Measure.ae_ae_of_ae_compProd hl',Measure.ae_ae_of_ae_compProd hu'] with y hy hh₁ hh₂
  rw [hy,Kernel.withDensity_apply η (by fun_prop)]
  exact ⟨by rw [← withDensity_const]; exact withDensity_mono hh₁,
    by rw [← withDensity_const]; exact withDensity_mono hh₂⟩

private theorem compProd_kernel_const_eq_prod {Y P I : Type*}
    [MeasurableSpace Y] [MeasurableSpace P] [MeasurableSpace I]
    (κ : Kernel Y P) [IsFiniteKernel κ] (dx : Measure I) [IsFiniteMeasure dx] :
    κ ⊗ₖ Kernel.const (Y×P) dx = κ ×ₖ Kernel.const Y dx := by
  ext y S hS
  rw [Kernel.compProd_apply hS,Kernel.prod_apply' _ _ _ hS,Kernel.const_apply]
  simp only [Kernel.const_apply]

private theorem condDistrib_graph_prod {P I Y : Type*}
    [MeasurableSpace P] [MeasurableSpace I] [MeasurableSpace Y]
    [StandardBorelSpace P] [StandardBorelSpace (P×I)] [Nonempty P] [Nonempty I]
    (g : P→Y) (hg : Measurable g) (ρ : Measure P) [IsFiniteMeasure ρ]
    (dx : ProbabilityMeasure I) :
    condDistrib id (g ∘ Prod.fst) (ρ.prod (dx : Measure I)) =ᵐ[ρ.map g]
      condDistrib id g ρ ×ₖ Kernel.const Y (dx : Measure I) := by
  let κ := condDistrib id g ρ
  let ref := ρ.prod (dx : Measure I)
  have hLabel : ref.map (g ∘ Prod.fst)=ρ.map g := by
    unfold ref
    rw [← Measure.map_map hg measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  rw [←hLabel]
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (hg.comp measurable_fst) measurable_id
  rw [hLabel]
  change (ρ.prod (dx : Measure I)).map (fun u : P×I => (g u.1,u)) =
    (ρ.map g) ⊗ₘ (κ ×ₖ Kernel.const Y (dx : Measure I))
  let m (x : P) := (g x,x)
  have hm : Measurable m := hg.prodMk measurable_id
  let assoc : (Y×P)×I ≃ᵐ Y×(P×I) := MeasurableEquiv.prodAssoc
  calc
    _ = ((ρ.map m).prod (dx : Measure I)).map assoc := by
      rw [← Measure.map_id (μ:=(dx : Measure I)), Measure.map_prod_map ρ (dx : Measure I) hm measurable_id]
      rw [Measure.map_map assoc.measurable (hm.prodMap measurable_id),Measure.map_id]
      rfl
    _ = (((ρ.map g) ⊗ₘ κ) ⊗ₘ Kernel.const (Y×P) (dx : Measure I)).map assoc := by
      rw [show ρ.map m=(ρ.map g) ⊗ₘ κ from (compProd_map_condDistrib (μ:=ρ) (X:=g) measurable_id.aemeasurable).symm,
        Measure.compProd_const]
    _ = _ := by
      change (((ρ.map g) ⊗ₘ κ) ⊗ₘ Kernel.const (Y×P) (dx : Measure I)).map MeasurableEquiv.prodAssoc = _
      rw [Measure.compProd_assoc',compProd_kernel_const_eq_prod]

/-- Conditioning a joint plaque law on a measurable label of its
graph keeps both density bounds relative to the product of the
conditional graph marginal and the same horizontal length law. -/
theorem conditional_plaque_density {P I Y : Type*}
    [MeasurableSpace P] [MeasurableSpace I] [MeasurableSpace Y]
    [StandardBorelSpace P] [StandardBorelSpace (P×I)] [Nonempty P] [Nonempty I]
    (ζ : ProbabilityMeasure (P×I)) (dx : ProbabilityMeasure I)
    (g : P→Y) (hg : Measurable g) (c C : ℝ≥0∞)
    (hl : c • plaqueProduct (dx : Measure I) (ζ : Measure (P×I))≤(ζ : Measure (P×I)))
    (hu : (ζ : Measure (P×I))≤C • plaqueProduct (dx : Measure I) (ζ : Measure (P×I))) :
    ∀ᵐ y ∂(ζ : Measure (P×I)).map (g ∘ Prod.fst),
      let κ := condDistrib id (g ∘ Prod.fst) (ζ : Measure (P×I)) y
      let ρ := (κ.map Prod.fst).prod (dx : Measure I)
      c • ρ≤κ ∧ κ≤C • ρ := by
  let m : Measure (P×I) := ζ
  let mP := m.map Prod.fst
  let R := mP.prod (dx : Measure I)
  let label := g ∘ (Prod.fst : P×I→P)
  let base := m.map label
  have hlabel : Measurable label := hg.comp measurable_fst
  have hBase : R.map label=base := by
    change (mP.prod (dx : Measure I)).map (g ∘ Prod.fst)=m.map (g ∘ Prod.fst)
    rw [← Measure.map_map hg measurable_fst, Measure.map_fst_prod,measure_univ,one_smul,Measure.map_map hg measurable_fst]
  let κ := condDistrib id label m
  let η := condDistrib id label R
  let κP := condDistrib id g mP
  have hκ : base ⊗ₘ κ=m.map (fun x => (label x,x)) :=
    compProd_map_condDistrib (μ:=m) (X:=label) measurable_id.aemeasurable
  have hη : base ⊗ₘ η=R.map (fun x => (label x,x)) := by
    rw [←hBase]
    exact compProd_map_condDistrib (μ:=R) (X:=label) measurable_id.aemeasurable
  have hLo : c • (base ⊗ₘ η)≤base ⊗ₘ κ := by
    rw [hκ,hη,←Measure.map_smul]
    exact Measure.map_mono hl (hlabel.prodMk measurable_id)
  have hHi : base ⊗ₘ κ≤C • (base ⊗ₘ η) := by
    rw [hκ,hη,←Measure.map_smul]
    exact Measure.map_mono hu (hlabel.prodMk measurable_id)
  have hCond : ∀ᵐ y ∂base, η y=(κP y).prod (dx : Measure I) := by
    have h := condDistrib_graph_prod g hg mP dx
    rw [Measure.map_map hg measurable_fst] at h
    filter_upwards [h] with y hy
    exact hy.trans (by rw [Kernel.prod_apply,Kernel.const_apply])
  have hP : ∀ᵐ y ∂base, (κ y).map Prod.fst=κP y := by
    have h₁ := condDistrib_map (X:=g) (Y:=id) (ν:=m)
      (f:=(Prod.fst : P×I→P)) hg.aemeasurable measurable_id.aemeasurable measurable_fst.aemeasurable
    have h₂ := condDistrib_comp (mβ:=‹MeasurableSpace Y›) (μ:=m) (Y:=id) label measurable_id.aemeasurable
      (f:=(Prod.fst : P×I→P)) measurable_fst
    filter_upwards [h₁,h₂] with y hy₁ hy₂
    rw [Kernel.map_apply _ measurable_fst] at hy₂
    exact hy₂.symm.trans hy₁.symm
  filter_upwards [ae_kernel_sandwich_of_compProd base κ η c C hLo hHi,hCond,hP] with y hy hη' hP'
  change c • ((κ y).map Prod.fst).prod (dx : Measure I)≤κ y ∧
    κ y≤C • ((κ y).map Prod.fst).prod (dx : Measure I)
  rw [hP']
  simpa only [hη'] using hy

#print axioms ae_kernel_sandwich_of_compProd
#print axioms conditional_plaque_density

end
end BasinCrisis
