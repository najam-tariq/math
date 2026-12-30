import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveReturnCellPartition
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveMovingArcExclusion

namespace AutonomousStrange.BaseProjective.MovingArcs

open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

/-- A nearby parameter can enter the same bad cut only with the
padding paid for by the two anchor moves. -/
theorem bad_nearby {U : Set ℝ} {w η speed : ℝ} (D : MovingArcs U w η speed)
    (hspd : 0 ≤ speed) {K : Set ℝ} (hKU : K⊆U) (hconv : Convex ℝ K)
    (ω : UnitAddCircle) (N : ℕ) {R δ t u : ℝ} (ht : t∈K) (hu : u∈K)
    (hnear : |u-t|≤δ) (hbad : t∈D.bad K ω N R) :
    u∈D.bad K ω N (R+2*speed*δ) := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp hbad
  have hk' : k.2.1≠k.2.2 := by
    intro he
    simp [he] at hk
  rw [if_neg hk'] at hk
  refine mem_iUnion.mpr ⟨k,?_⟩
  rw [if_neg hk']
  let v := (((k.1.1:ℤ)+1) • ω)
  let X (s : ℝ) := D.anchor k.2.1 s+v
  let Y (s : ℝ) := D.anchor k.2.2 s
  have hmove (i : InitialArcLabel) : dist (D.anchor i u) (D.anchor i t) ≤ speed*δ :=
    (D.anchor_moves_le hKU hconv i hu ht).trans (mul_le_mul_of_nonneg_left hnear hspd)
  have hx : dist (X t) (X u) ≤ speed*δ := by
    change dist (D.anchor k.2.1 t+v) (D.anchor k.2.1 u+v) ≤ _
    rw [dist_add_right,dist_comm]
    exact hmove _
  have hc : dist (Y t) (X t) ≤ R := hk.2
  have hh := (dist_triangle (Y u) (Y t) (X u)).trans
    (add_le_add (hmove k.2.2) ((dist_triangle (Y t) (X t) (X u)).trans (add_le_add hc hx)))
  exact ⟨hu,by change dist (Y u) (X u) ≤ _; linarith only [hh]⟩

/-- Instead of taking one surviving interval, partition an entire
parent interval and retain all safe pieces. The lost parameter
measure is bounded by the padded exclusion volume. -/
theorem exclusion_partition_with_labels {ι : Type*} {U : Set ℝ} {w η speed : ℝ} (D : MovingArcs U w η speed)
    (hη : 0 < η) (hspd : 0 ≤ speed) {l r δ σ ε : ℝ} (hlr : l < r) (hδ : 0 < δ)
    (hKU : Icc l r⊆U) {ω : UnitAddCircle} (hσ : 0 < σ) (hω : ω∈BaseDiophantine.good σ)
    (N : ℕ) (hgap : ε+w ≤ σ/(N:ℝ)^2) (good : ι→ℝ→Prop)
    (hlabel : ∀ t∈Ioo l r, ∃ i, ∀ u∈Ioo l r, |u-t|≤δ → good i u) :
    ∃ (C : ℕ) (keep : Fin C→Bool) (label : Fin C→ι) (left right : Fin C→ℝ),
      0 < C ∧ (C:ℝ) ≤ (r-l)/δ+1 ∧
      (∀ j, l ≤ left j ∧ left j < right j ∧ right j ≤ r ∧ right j-left j ≤ δ ∧
        right j-left j = (r-l)/(C:ℝ)) ∧
      Pairwise (fun i j => Disjoint (Ioo (left i) (right i)) (Ioo (left j) (right j))) ∧
      (∀ j, keep j=true → ∀ τ∈Ioo (left j) (right j), ∀ n : ℕ, 0 < n → n≤N →
        ∀ x∈D.region τ, ∀ y∈D.region τ, ε < dist y (x+(n:ℤ) • ω)) ∧
      (∀ j, ∀ τ∈Ioo (left j) (right j), good (label j) τ) ∧
      volume (Ioo l r \ ⋃ j, if keep j then Ioo (left j) (right j) else ∅) ≤
        ENNReal.ofReal (128*(N:ℝ)*(ε+2*w+4*speed*δ)/η) := by
  classical
  let K := Icc l r
  let R := ε+2*w
  let midBad := D.bad K ω N (R+2*speed*δ)
  let large := D.bad K ω N (R+4*speed*δ)
  let valid (keep : Bool) (u : ℝ) :=
    if keep then u∉D.bad K ω N R else u∈large
  have hchoice (t : ℝ) (ht : t∈Ioo l r) : ∃ keep, ∀ u∈Ioo l r, |u-t|≤δ → valid keep u := by
    have htK : t∈K := Ioo_subset_Icc_self ht
    by_cases hbad : t∈midBad
    · refine ⟨false,fun u hu hn => ?_⟩
      change u∈large
      have h := D.bad_nearby hspd hKU (convex_Icc l r) ω N htK (Ioo_subset_Icc_self hu) hn hbad
      simpa only [show (R+2*speed*δ)+2*speed*δ=R+4*speed*δ by ring] using h
    · refine ⟨true,fun u hu hn => ?_⟩
      change u∉D.bad K ω N R
      intro huBad
      have hn' : |t-u|≤δ := by rwa [abs_sub_comm]
      exact hbad (D.bad_nearby hspd hKU (convex_Icc l r) ω N (Ioo_subset_Icc_self hu) htK hn' huBad)
  let combined (i : Bool×ι) (u : ℝ) := valid i.1 u ∧ good i.2 u
  have hBoth (t : ℝ) (ht : t∈Ioo l r) : ∃ i, ∀ u∈Ioo l r, |u-t|≤δ → combined i u := by
    obtain ⟨k,hk⟩ := hchoice t ht
    obtain ⟨i,hi⟩ := hlabel t ht
    exact ⟨(k,i),fun u hu hn => ⟨hk u hu hn,hi u hu hn⟩⟩
  obtain ⟨C,choice,left,right,hC,hcount,hI,hpair,hvalid,hcover⟩ :=
    returnChoice_partition combined hlr hδ hBoth
  let keep (j : Fin C) := (choice j).1
  let label (j : Fin C) := (choice j).2
  let piece (j : Fin C) := Ioo (left j) (right j)
  let all := ⋃ j,piece j
  let kept := ⋃ j,if keep j then piece j else ∅
  have hsub (j : Fin C) : piece j⊆Ioo l r :=
    fun _ hu => ⟨(hI j).1.trans_lt hu.1,hu.2.trans_le (hI j).2.2.1⟩
  have hAll : all⊆Ioo l r := iUnion_subset hsub
  have hAllMeas : MeasurableSet all := MeasurableSet.iUnion fun _ => measurableSet_Ioo
  have hAllFin : volume all ≠ ∞ := by rw [hcover,Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hnull : volume (Ioo l r \ all)=0 := by
    rw [measure_diff hAll hAllMeas.nullMeasurableSet hAllFin,hcover,tsub_self]
  refine ⟨C,keep,label,left,right,hC,hcount,hI,hpair,?_,fun j u hu => (hvalid j u hu).2,?_⟩
  · intro j hj u hu n hn hnN x hx y hy
    have hv := (hvalid j u hu).1
    change (if keep j then u∉D.bad K ω N R else u∈large) at hv
    rw [if_pos hj] at hv
    exact D.self_separation_of_not_bad hKU hσ hω hn hnN hgap (Ioo_subset_Icc_self (hsub j hu)) hv hx hy
  · have hLost : Ioo l r \ kept ⊆ (Ioo l r \ all) ∪ large := by
      intro u hu
      by_cases hall : u∈all
      · right
        obtain ⟨j,hj⟩ := mem_iUnion.mp hall
        have hk : keep j≠true := by
          intro h
          apply hu.2
          exact mem_iUnion.mpr ⟨j,by rw [if_pos h]; exact hj⟩
        have he : keep j=false := by cases e : keep j <;> simp_all
        have hv := (hvalid j u hj).1
        change (if keep j then u∉D.bad K ω N R else u∈large) at hv
        simpa only [he,Bool.false_eq_true,if_false] using hv
      · exact Or.inl ⟨hu.1,hall⟩
    change volume (Ioo l r \ kept) ≤ _
    refine (measure_mono hLost).trans ((measure_union_le _ _).trans ?_)
    rw [hnull,zero_add]
    exact D.bad_volume_le hη hKU (convex_Icc l r) ω N _

/-- The self-separation partition with no extra labels. -/
theorem exclusion_partition {U : Set ℝ} {w η speed : ℝ} (D : MovingArcs U w η speed)
    (hη : 0 < η) (hspd : 0 ≤ speed) {l r δ σ ε : ℝ} (hlr : l < r) (hδ : 0 < δ)
    (hKU : Icc l r⊆U) {ω : UnitAddCircle} (hσ : 0 < σ) (hω : ω∈BaseDiophantine.good σ)
    (N : ℕ) (hgap : ε+w ≤ σ/(N:ℝ)^2) :
    ∃ (C : ℕ) (keep : Fin C→Bool) (left right : Fin C→ℝ),
      0 < C ∧ (C:ℝ) ≤ (r-l)/δ+1 ∧
      (∀ j, l ≤ left j ∧ left j < right j ∧ right j ≤ r ∧ right j-left j ≤ δ ∧
        right j-left j = (r-l)/(C:ℝ)) ∧
      Pairwise (fun i j => Disjoint (Ioo (left i) (right i)) (Ioo (left j) (right j))) ∧
      (∀ j, keep j=true → ∀ τ∈Ioo (left j) (right j), ∀ n : ℕ, 0 < n → n≤N →
        ∀ x∈D.region τ, ∀ y∈D.region τ, ε < dist y (x+(n:ℤ) • ω)) ∧
      volume (Ioo l r \ ⋃ j, if keep j then Ioo (left j) (right j) else ∅) ≤
        ENNReal.ofReal (128*(N:ℝ)*(ε+2*w+4*speed*δ)/η) := by
  obtain ⟨C,keep,_,left,right,hC,hcount,hI,hpair,hs,_,hloss⟩ :=
    exclusion_partition_with_labels D hη hspd hlr hδ hKU hσ hω N hgap (fun (_ : Unit) _ => True)
      (fun _ _ => ⟨(),fun _ _ _ => trivial⟩)
  exact ⟨C,keep,left,right,hC,hcount,hI,hpair,hs,hloss⟩

#print axioms bad_nearby
#print axioms exclusion_partition_with_labels
#print axioms exclusion_partition

end
end AutonomousStrange.BaseProjective.MovingArcs
