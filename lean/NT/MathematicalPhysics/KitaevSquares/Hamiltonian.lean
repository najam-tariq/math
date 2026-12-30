import NT.MathematicalPhysics.KitaevSquares.Profile
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace LocalSquares

open Finset

noncomputable section

def width_pos (k : ℕ) : 0 < width k := by simp [width]
def width_gt_one (k : ℕ) : 1 < width k := by unfold width; omega

def spinOn (F : Config) (k : ℕ) : Spin (width k) :=
  fun v=> decide (embedded k v∈F)

theorem on_sample (k : ℕ) (s : Spin (width k)) : spinOn (sample k s) k=s := by
  funext v
  unfold spinOn
  cases h : s v
  · exact decide_eq_false (fun hn=>Bool.false_ne_true (h ▸ (sample_at s v).mp hn))
  · exact decide_eq_true ((sample_at s v).mpr h)

theorem on_sample_other {k l : ℕ} (h : k≠l) (s : Spin (width k)) :
    spinOn (sample k s) l=zeroSpin := by
  funext v
  apply decide_eq_false
  intro hn
  obtain ⟨w,_,he⟩ := mem_sample.mp hn
  exact distinct_squares h w v he

def OnCage (x : Site) := ∃ k : ℕ, ∃ v : V (width k), embedded k v=x

def Bond (x y : Site) : Prop :=
  ∃ k : ℕ, ∃ v : V (width k),
    (embedded k v=x ∧ embedded k (next v)=y) ∨
      (embedded k v=y ∧ embedded k (next v)=x)

theorem bond_adjacent {x y : Site} (h : Bond x y) : gridAdjacent x y := by
  obtain ⟨k,v,h⟩ := h
  have hw : gridAdjacent (embedded k v) (embedded k (next v)) :=
    (translated_adjacent _ _ _).mpr (sq_walk v)
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hw
  · exact gridAdjacent_symm hw

theorem on_cage_neighbor {k : ℕ} {v w : V (width k)}
    (h : gridAdjacent (embedded k v) (embedded k w)) :
    Bond (embedded k v) (embedded k w) := by
  have hh := (translated_adjacent (xOrigin k) (sq v) (sq w)).mp h
  rcases sq_no_chord (width_gt_one k) hh with he|he
  · exact ⟨k,v,Or.inl ⟨rfl,congrArg (embedded k) he.symm⟩⟩
  · exact ⟨k,w,Or.inr ⟨rfl,congrArg (embedded k) he.symm⟩⟩

open Classical in
def cageOf (x : Site) : Finset ℕ :=
  if h : OnCage x then {Nat.find h} else ∅

theorem cageOf_mem {k : ℕ} {v : V (width k)} {x : Site} (h : embedded k v=x) :
    k∈cageOf x := by
  have h' : OnCage x := ⟨k,v,h⟩
  rw [cageOf,dif_pos h']
  obtain ⟨w,hw⟩ := Nat.find_spec h'
  have hEq : k=Nat.find h' := by
    by_contra hh
    exact distinct_squares hh v w (h.trans hw.symm)
  exact mem_singleton.mpr hEq

def touched (F : Config) : Finset ℕ := F.biUnion cageOf

theorem touched_of_mem {F : Config} {k : ℕ} {v : V (width k)} (h : embedded k v∈F) :
    k∈touched F := mem_biUnion.mpr ⟨_,h,cageOf_mem rfl⟩

def cageCost (F : Config) (k : ℕ) : ℝ := perimeterEnergy (width_pos k) (spinOn F k)

theorem cageCost_nonneg (F : Config) (k : ℕ) : 0≤cageCost F k := by
  rcases perimeter_gap (width_pos k) (spinOn F k) with h|h
  · simp [cageCost,h.2]
  · exact zero_le_one.trans h

theorem cageCost_zero {F : Config} {k : ℕ} (h : k∉touched F) : cageCost F k=0 := by
  have hzero : spinOn F k=zeroSpin := funext (fun v=>decide_eq_false (fun hv=>h (touched_of_mem hv)))
  rw [cageCost,hzero]
  exact constant_perimeter_energy _ false

theorem cageCost_summable (F : Config) : Summable (cageCost F) :=
  summable_of_ne_finset_zero (s:=touched F) (fun k hk=>cageCost_zero hk)

open Classical in
def exterior (x : Site) : ℝ := if OnCage x then 0 else 1

open Classical in
def extraCoupling (x y : Site) : ℝ :=
  if gridAdjacent x y ∧ ¬Bond x y then (1/2:ℝ) else 0

theorem exterior_nonneg (x : Site) : 0≤exterior x := by unfold exterior; split <;> norm_num
theorem extra_nonneg (x y : Site) : 0≤extraCoupling x y := by unfold extraCoupling; split <;> norm_num

/-- The vacuum-normalized diagonal energy on finite spin flips. The
half factor in the ordered-pair coupling counts each grid edge once. -/
def energy (F : Config) : ℝ :=
  (∑' k : ℕ, cageCost F k)+(∑ x∈F, exterior x)+(∑ x∈F, ∑ y∈F, extraCoupling x y)

theorem energy_vacuum : energy ∅=0 := by
  have h (k : ℕ) : cageCost ∅ k=0 := cageCost_zero (by simp [touched])
  simp [energy,h]

theorem energy_gap {F : Config} (hF : F≠∅) : 1≤energy F := by
  have hpos : 0≤∑' k : ℕ, cageCost F k := tsum_nonneg (cageCost_nonneg F)
  have hext : 0≤∑ x∈F, exterior x := sum_nonneg (fun x _=>exterior_nonneg x)
  have hextra : 0≤∑ x∈F, ∑ y∈F, extraCoupling x y :=
    sum_nonneg (fun x _=>sum_nonneg (fun y _=>extra_nonneg x y))
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hF
  classical
  by_cases h : OnCage x
  · obtain ⟨k,v,he⟩ := h
    have hspin : spinOn F k v=true := decide_eq_true (he ▸ hx)
    have hc : 1≤cageCost F k := by
      rcases perimeter_gap (width_pos k) (spinOn F k) with hr|hg
      · have hh := congrFun hr.1 v
        rw [hspin] at hh
        contradiction
      · exact hg
    have hs := (cageCost_summable F).le_tsum k (fun i _=>cageCost_nonneg F i)
    unfold energy
    linarith
  · have hs : exterior x ≤ ∑ y∈F, exterior y :=
      single_le_sum (fun y _=>exterior_nonneg y) hx
    rw [exterior,if_neg h] at hs
    unfold energy
    linarith

theorem energy_sample (k : ℕ) (s : Spin (width k)) :
    energy (sample k s)=perimeterEnergy (width_pos k) s := by
  classical
  have hF : (∑' l, cageCost (sample k s) l)=cageCost (sample k s) k := by
    refine tsum_eq_single k (fun l hl=>?_ )
    rw [cageCost,on_sample_other hl.symm]
    exact constant_perimeter_energy _ false
  have he : (∑ x∈sample k s, exterior x)=0 := by
    refine sum_eq_zero (fun x hx=>?_ )
    obtain ⟨v,_,rfl⟩ := mem_sample.mp hx
    rw [exterior,if_pos (show OnCage (embedded k v) from ⟨k,v,rfl⟩)]
  have hC : (∑ x∈sample k s, ∑ y∈sample k s, extraCoupling x y)=0 := by
    refine sum_eq_zero (fun x hx=>sum_eq_zero (fun y hy=>?_))
    obtain ⟨v,_,rfl⟩ := mem_sample.mp hx
    obtain ⟨w,_,rfl⟩ := mem_sample.mp hy
    rw [extraCoupling,if_neg (fun h=>h.2 (on_cage_neighbor h.1))]
  rw [energy,hF,he,hC,cageCost,on_sample,add_zero,add_zero]

theorem energy_signed_sample (k : ℕ) :
    signedTest (fun s=>energy (sample k s)) = -(1/2) := by
  simp_rw [energy_sample]
  exact signed_perimeter_energy (width_pos k)

theorem exact_gap_witness : ∃ F : Config, F≠∅ ∧ energy F=1 := by
  classical
  let x : Site := (0,-1)
  have hx : ¬ OnCage x := by
    rintro ⟨k,v,h⟩
    have hp := (sq_box v).2.2.1
    have he := congrArg Prod.snd h
    change (sq v).2= -1 at he
    omega
  refine ⟨{x},by simp,?_⟩
  have hg (k : ℕ) : cageCost {x} k=0 := by
    have he : spinOn {x} k=zeroSpin := by
      funext v
      exact decide_eq_false (fun hv=>hx ⟨k,v,mem_singleton.mp hv⟩)
    rw [cageCost,he]
    exact constant_perimeter_energy _ false
  have hc : extraCoupling x x=0 := by
    rw [extraCoupling,if_neg]
    intro h
    have hh := h.1
    unfold gridAdjacent at hh
    omega
  simp [energy,hg,exterior,hx,hc]

#print axioms energy_gap
#print axioms exact_gap_witness
#print axioms energy_signed_sample

end
end LocalSquares
