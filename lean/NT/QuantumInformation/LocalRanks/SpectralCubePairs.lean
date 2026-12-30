import NT.QuantumInformation.LocalRanks.SimplexMarginal
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset MeasureTheory Set
open scoped BigOperators ENNReal
namespace SeparableVolume
noncomputable section

def centeredCube (I : Type*) (r : ℝ) : Set (I→ℝ) :=
  Set.pi Set.univ (fun _ => Icc (-r) r)

lemma mem_centeredCube {I : Type*} {r : ℝ} {x : I→ℝ} :
    x∈centeredCube I r ↔ ∀ i,|x i|≤r := by
  simp only [centeredCube,Set.mem_pi,Set.mem_univ,forall_true_left,Set.mem_Icc,abs_le]

lemma cube_measurable (I : Type*) [Fintype I] (r : ℝ) : MeasurableSet (centeredCube I r) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Icc

theorem cube_volume (I : Type*) [Fintype I] (r : ℝ) :
    volume (centeredCube I r)=(ENNReal.ofReal (2*r))^Fintype.card I := by
  unfold centeredCube
  rw [volume_pi_pi]
  simp only [Real.volume_Icc,Finset.prod_const,Finset.card_univ]
  rw [sub_neg_eq_add,two_mul]

def cubePairBand (k : ℕ) : Set ((Fin k→ℝ)×(Fin k→ℝ)) :=
  {p | p.1∈centeredCube (Fin k) 1 ∧ p.2∈centeredCube (Fin k) 1 ∧
    |(∑ i,p.1 i)+(∑ i,p.2 i)|≤1/2}

lemma cubePairBand_measurable (k : ℕ) : MeasurableSet (cubePairBand k) := by
  have h₁ : Measurable (fun p : (Fin k→ℝ)×(Fin k→ℝ) => ∑ i,p.1 i) :=
    Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).comp measurable_fst)
  have h₂ : Measurable (fun p : (Fin k→ℝ)×(Fin k→ℝ) => ∑ i,p.2 i) :=
    Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).comp measurable_snd)
  exact ((cube_measurable _ _).preimage measurable_fst).inter
    (((cube_measurable _ _).preimage measurable_snd).inter
      (measurableSet_le (continuous_abs.measurable.comp (h₁.add h₂)) measurable_const))

def cubeBinIndex (k : ℕ) (x : Fin k→ℝ) : ℕ := ⌊2*((∑ i,x i)+(k:ℝ))⌋₊

def cubeBin (k j : ℕ) : Set (Fin k→ℝ) :=
  {x | x∈centeredCube (Fin k) 1 ∧ cubeBinIndex k x=j}

lemma cubeBin_measurable (k j : ℕ) : MeasurableSet (cubeBin k j) := by
  have h : Measurable (fun x : Fin k→ℝ => ∑ i,x i) :=
    Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hm : Measurable (cubeBinIndex k) :=
    Nat.measurable_floor.comp (measurable_const.mul (h.add measurable_const))
  exact (cube_measurable _ _).inter (measurableSet_eq_fun hm measurable_const)

lemma cube_total_bounds {k : ℕ} {x : Fin k→ℝ} (hx : x∈centeredCube (Fin k) 1) :
    -(k:ℝ)≤∑ i,x i ∧ (∑ i,x i)≤(k:ℝ) := by
  rw [mem_centeredCube] at hx
  exact ⟨by simpa using (Finset.sum_le_sum fun (i:Fin k) (_:i∈Finset.univ) => (abs_le.mp (hx i)).1),
    by simpa using (Finset.sum_le_sum fun (i:Fin k) (_:i∈Finset.univ) => (abs_le.mp (hx i)).2)⟩

lemma cubeBin_index_le {k : ℕ} {x : Fin k→ℝ} (hx : x∈centeredCube (Fin k) 1) :
    cubeBinIndex k x≤4*k := by
  have h := cube_total_bounds hx
  have h0 : 0≤2*((∑ i,x i)+(k:ℝ)) := by linarith only [h.1]
  have hf := Nat.floor_le h0
  have hh : (cubeBinIndex k x:ℝ)≤(4*k:ℕ) := by
    push_cast
    exact hf.trans (by linarith only [h.2])
  exact_mod_cast hh

lemma cubeBin_covers (k : ℕ) :
    (⋃ j∈Finset.range (4*k+1),cubeBin k j)=centeredCube (Fin k) 1 := by
  ext x
  simp only [Set.mem_iUnion,Set.mem_setOf_eq,exists_prop,cubeBin]
  constructor
  · rintro ⟨_,_,hx,_⟩
    exact hx
  · intro hx
    exact ⟨cubeBinIndex k x,Finset.mem_range.mpr (Nat.lt_succ_of_le (cubeBin_index_le hx)),hx,rfl⟩

lemma cubeBin_eq_closeness {k j : ℕ} {x y : Fin k→ℝ}
    (hx : x∈cubeBin k j) (hy : y∈cubeBin k j) :
    |(∑ i,x i)-(∑ i,y i)|≤1/2 := by
  have h₁ := cube_total_bounds hx.1
  have h₂ := cube_total_bounds hy.1
  have hx0 : 0≤2*((∑ i,x i)+(k:ℝ)) := by linarith only [h₁.1]
  have hy0 : 0≤2*((∑ i,y i)+(k:ℝ)) := by linarith only [h₂.1]
  have hxL := Nat.floor_le hx0
  have hyL := Nat.floor_le hy0
  have hxU := Nat.lt_floor_add_one (2*((∑ i,x i)+(k:ℝ)))
  have hyU := Nat.lt_floor_add_one (2*((∑ i,y i)+(k:ℝ)))
  rw [← show cubeBinIndex k x=⌊2*((∑ i,x i)+(k:ℝ))⌋₊ from rfl,hx.2] at hxL hxU
  rw [← show cubeBinIndex k y=⌊2*((∑ i,y i)+(k:ℝ))⌋₊ from rfl,hy.2] at hyL hyU
  rw [abs_le]
  constructor <;> linarith only [hxL,hxU,hyL,hyU]

theorem cubePair_volume_lower (k : ℕ) :
    ((volume : Measure (Fin k→ℝ)).prod volume).real (cubePairBand k)≥
      (2:ℝ)^(2*k)/(4*(k:ℝ)+1) := by
  classical
  let μ : Measure (Fin k→ℝ) := volume
  let ν := μ.prod μ
  let T := Finset.range (4*k+1)
  let P (j : ℕ) := cubeBin k j ×ˢ ((fun y : Fin k→ℝ => -y) ⁻¹' cubeBin k j)
  have hn : MeasurePreserving (fun y : Fin k→ℝ => -y) μ μ := Measure.measurePreserving_neg μ
  have hd : (⋃ j∈T,P j) ⊆ cubePairBand k := by
    intro p hp
    simp only [Set.mem_iUnion,exists_prop,P,Set.mem_prod,Set.mem_preimage] at hp
    obtain ⟨j,_,ha,hb⟩ := hp
    change p.1∈centeredCube (Fin k) 1 ∧ p.2∈centeredCube (Fin k) 1 ∧ _
    have hbb : p.2∈centeredCube (Fin k) 1 := by
      have hb' := mem_centeredCube.mp hb.1
      exact mem_centeredCube.mpr fun i => by simpa only [Pi.neg_apply,abs_neg] using hb' i
    refine ⟨ha.1,hbb,?_⟩
    have hh := cubeBin_eq_closeness ha hb
    simpa only [Pi.neg_apply,Finset.sum_neg_distrib,sub_neg_eq_add] using hh
  have hbinfinite (j : ℕ) : μ (cubeBin k j)≠⊤ :=
    ne_top_of_le_ne_top (by simp [μ,cube_volume,Fintype.card_fin])
      (measure_mono fun _ h => h.1)
  have hPmeas (j : ℕ) : MeasurableSet (P j) :=
    (cubeBin_measurable _ _).prod ((cubeBin_measurable _ _).preimage hn.measurable)
  have hPvol (j : ℕ) : ν (P j) = (μ (cubeBin k j))^2 := by
    unfold P ν
    rw [Measure.prod_prod,hn.measure_preimage (cubeBin_measurable _ _).nullMeasurableSet,pow_two]
  have hPfinite (j : ℕ) : ν (P j)≠⊤ := by rw [hPvol]; exact ENNReal.pow_ne_top (hbinfinite _)
  have hbandfinite : ν (cubePairBand k)≠⊤ := by
    suffices ν (cubePairBand k)≤ν (centeredCube (Fin k) 1 ×ˢ centeredCube (Fin k) 1) from
      ne_top_of_le_ne_top (by
        rw [show ν=volume.prod volume from rfl,Measure.prod_prod,cube_volume]
        exact ENNReal.mul_ne_top (by simp) (by simp)) this
    exact measure_mono fun _ h => ⟨h.1,h.2.1⟩
  have hbinD : (T:Set ℕ).PairwiseDisjoint (cubeBin k) := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr (fun x hi hj => hij ?_)
    exact hi.2.symm.trans hj.2
  have hPD : (T:Set ℕ).PairwiseDisjoint P := by
    intro i hi j hj hij
    exact Set.disjoint_left.mpr fun p hp hp' =>
      (Set.disjoint_left.mp (hbinD hi hj hij)) hp.1 hp'.1
  have hb : (∑ j∈T,μ.real (cubeBin k j))=(2:ℝ)^k := by
    rw [← measureReal_biUnion_finset hbinD (fun j _ => cubeBin_measurable _ _) (fun j _ => hbinfinite j),
      cubeBin_covers]
    simp [Measure.real,cube_volume,μ,Fintype.card_fin]
  have h := measureReal_mono (μ:=ν) hd hbandfinite
  rw [measureReal_biUnion_finset hPD (fun j _ => hPmeas j) (fun j _ => hPfinite j)] at h
  have h' : (∑ j∈T,(μ.real (cubeBin k j))^2)≤ν.real (cubePairBand k) := by
    simpa only [Measure.real,hPvol,ENNReal.toReal_pow] using h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun j => μ.real (cubeBin k j)) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul,T,Finset.card_range,mul_one] at hcs
  change ((∑ j∈T,μ.real (cubeBin k j))^2)≤_ at hcs
  rw [hb] at hcs
  apply (div_le_iff₀ (by positivity : 0<4*(k:ℝ)+1)).mpr
  rw [mul_comm, pow_mul]
  refine hcs.trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_right h' (by positivity : 0≤(4:ℝ)*k+1)

#print axioms cubePair_volume_lower
end
end SeparableVolume
