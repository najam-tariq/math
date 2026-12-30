import NT.DynamicalSystems.InformationDimension.FirstHit
import NT.DynamicalSystems.InformationDimension.WordMass

open Set MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal

namespace FOY
noncomputable section

/-- The address cylinder whose first `k` symbols have ones at exactly the positions in `s`. -/
def bitCylinder {k : ℕ} (s : Finset (Fin k)) : Set Address :=
  {x | ∀ i : Fin k, x i = (if i ∈ s then true else false)}

theorem bitCylinder_measurable {k : ℕ} (s : Finset (Fin k)) :
    MeasurableSet (bitCylinder s) := by
  rw [show bitCylinder s = ⋂ i : Fin k,
    (fun (x : Address) => x i) ⁻¹' {(if i ∈ s then true else false)} by
      ext x; simp [bitCylinder]]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i.val (MeasurableSet.singleton _)

theorem bitCylinder_disjoint {k : ℕ} {s u : Finset (Fin k)} (hne : s ≠ u) :
    Disjoint (bitCylinder s) (bitCylinder u) := by
  refine Set.disjoint_left.mpr fun x hs hu => hne ?_
  ext i
  have hs' := hs i
  have hu' := hu i
  classical
  by_cases hs'' : i ∈ s <;> by_cases hu'' : i ∈ u <;> simp_all

namespace Params

theorem bitCylinder_mass (P : Params) {k : ℕ} (s : Finset (Fin k)) :
    P.addressLaw.real (bitCylinder s) = weight P.p s := by
  let digit (i : ℕ) : Bool := if h : i < k then
    (if (⟨i,h⟩ : Fin k) ∈ s then true else false) else false
  have he : bitCylinder s = Set.pi (↑(Finset.range k) : Set ℕ) (fun i => {digit i}) := by
    ext x
    simp only [bitCylinder,Set.mem_setOf_eq,Set.mem_pi,Finset.mem_coe,Finset.mem_range,
      Set.mem_singleton_iff]
    constructor
    · intro h i hi
      simpa [digit,hi] using h (⟨i,hi⟩ : Fin k)
    · intro h i
      simpa [digit,i.isLt] using h i i.isLt
  change (infinitePi (fun _ : ℕ => P.bitMass.toMeasure) (bitCylinder s)).toReal = _
  rw [he,infinitePi_pi _ (fun _ _ => MeasurableSet.singleton _),ENNReal.toReal_prod,
    ← Fin.prod_univ_eq_prod_range]
  change (∏ i : Fin k, P.bitMass.toMeasure.real {digit i}) = _
  simp_rw [P.bit_singleton_real]
  have hterm (i : Fin k) : cond (digit i) P.p (1-P.p) = if i ∈ s then P.p else 1-P.p := by
    by_cases hi : i ∈ s <;> simp [digit,i.isLt,hi]
  simp only [hterm]
  rw [Finset.prod_ite]
  have hs₁ : (Finset.univ.filter (· ∈ s)) = s := by ext; simp
  have hs₂ : (Finset.univ.filter (· ∉ s)) = Finset.univ \ s := by ext; simp
  rw [hs₁,hs₂,Finset.prod_const,Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.subset_univ s),Finset.card_univ,Fintype.card_fin]
  rfl

def typeEvent (k m : ℕ) : Set Address :=
  ⋃ s ∈ (Finset.univ : Finset (Fin k)).powersetCard m, bitCylinder s

theorem typeEvent_measurable (k m : ℕ) : MeasurableSet (typeEvent k m) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) (fun s _ => bitCylinder_measurable s)

theorem typeEvent_mass (P : Params) (k m : ℕ) :
    P.addressLaw.real (typeEvent k m) = binomialMass P.p k m := by
  rw [typeEvent,measureReal_def,measure_biUnion_finset
    (fun _ _ _ _ hne => bitCylinder_disjoint hne) (fun s _ => bitCylinder_measurable s),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  change ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard m, P.addressLaw.real (bitCylinder s) = _
  simp_rw [P.bitCylinder_mass]
  exact weight_binomial P.p k m

theorem walk_eq_sum (f : Bool → ℝ) (x : Address) (n : ℕ) :
    walk f x n = ∑ i ∈ Finset.range n, f (x i) := by
  induction n with
  | zero => simp [walk]
  | succ n ih => rw [walk,ih,Finset.sum_range_succ]

theorem walk_of_bitCylinder {k : ℕ} {s : Finset (Fin k)} {x : Address}
    (hx : x ∈ bitCylinder s) (f : Bool → ℝ) :
    walk f x k = wordSum s (f false) (f true) := by
  rw [walk_eq_sum, ← Fin.sum_univ_eq_sum_range,wordSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hx i]
  split <;> rfl

/-- On the entire binomial type event the first hit has the claimed length,
and its information cost is the value used to center the rare bin. -/
theorem typeEvent_firstHit (P : Params) {k m : ℕ} {t : ℝ}
    (hk : 0<k) (hA : P.a₀≤P.a₁)
    (hL : t ≤ (k:ℝ)*P.a₀+P.d*m) (hU : (k:ℝ)*P.a₀+P.d*m < t+P.a₀)
    {x : Address} (hx : x ∈ typeEvent k m) :
    P.stopTime t x = k ∧ walk P.info x (P.stopTime t x) = (k:ℝ)*P.b ((m:ℝ)/k) := by
  obtain ⟨s,hs,hxs⟩ := Set.mem_iUnion₂.mp hx
  have hcard : s.card = m := (Finset.mem_powersetCard.mp hs).2
  have hcost : P.partialCost k x = (k:ℝ)*P.a₀+P.d*m := by
    rw [partialCost,walk_of_bitCylinder hxs,wordSum_eq,hcard]
    rfl
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hlow := (P.cost_bounds (x j)).1
  rw [min_eq_left hA] at hlow
  have hsucc : P.partialCost k x = P.partialCost j x + P.cost (x j) := by
    rw [hj]
    rfl
  have hjt : P.partialCost j x < t := by linarith only [hcost,hU,hsucc,hlow]
  have hlo := (P.before_hit_iff t x j).2 hjt
  have hhi : P.stopTime t x ≤ k := Nat.find_min' (P.exists_hit t x) (hcost.symm ▸ hL)
  have htau : P.stopTime t x = k := by omega
  refine ⟨htau,?_⟩
  rw [htau,walk_of_bitCylinder hxs,wordSum_eq,hcard,b]
  change (k:ℝ)*P.b₀+P.e*m=(k:ℝ)*(P.b₀+P.e*((m:ℝ)/k))
  have hkn : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp [hkn]

#print axioms bitCylinder_mass
#print axioms typeEvent_mass
#print axioms typeEvent_firstHit

end Params
end
end FOY
