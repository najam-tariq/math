import NT.MetricGeometry.SparseBranches.SparseScales
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set
namespace SparseBranching
noncomputable section

abbrev RealPosition := Set.Icc (0:ℝ) 1

def dyadicPoint {n : ℕ} (t : Position n) : RealPosition :=
  ⟨(t.val:ℝ)/(2:ℝ)^n,by
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^n)).mpr
      rw [one_mul]
      have hh : (t.val:ℝ)≤((2^n:ℕ):ℝ) :=
        by exact_mod_cast (by have := t.isLt; omega : t.val≤2^n)
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh⟩

theorem dyadicPoint_injective (n : ℕ) : Function.Injective (dyadicPoint (n:=n)) := by
  intro s t h
  have hv : (s.val:ℝ)/(2:ℝ)^n=(t.val:ℝ)/(2:ℝ)^n := congrArg Subtype.val h
  have hr : (s.val:ℝ)=(t.val:ℝ) := by
    have hn : (2:ℝ)^n≠0 := by positivity
    field_simp [hn] at hv
    exact hv
  exact Fin.ext (by exact_mod_cast hr)

theorem dyadicPoint_double (n : ℕ) (t : Position n) : dyadicPoint (doublePosition n t)=dyadicPoint t := by
  apply Subtype.ext
  change ((2*t.val:ℕ):ℝ)/(2:ℝ)^(n+1)=(t.val:ℝ)/(2:ℝ)^n
  push_cast
  rw [pow_succ]
  field_simp

/-- The actual arclength positions at which the j-th bit can change. -/
def wormholeSet (n : ℕ) (j : BranchBit n) : Set RealPosition :=
  dyadicPoint '' {t : Position n | midpointAt t j}

theorem wormholeSet_finite (n : ℕ) (j : BranchBit n) : (wormholeSet n j).Finite :=
  (Set.toFinite _).image _

theorem wormholeSet_nonempty (n : ℕ) (j : BranchBit n) : (wormholeSet n j).Nonempty := by
  let t : Position n := ⟨2^(n-bitLevel j),by
    apply Nat.lt_succ_of_le
    exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)⟩
  exact ⟨dyadicPoint t,t,⟨0,by simp [t]⟩,rfl⟩

theorem wormholeSet_unique {n : ℕ} {x : RealPosition} {i j : BranchBit n}
    (hi : x∈wormholeSet n i) (hj : x∈wormholeSet n j) : i=j := by
  obtain ⟨s,hs,hxs⟩ := hi
  obtain ⟨t,ht,hxt⟩ := hj
  have hst := dyadicPoint_injective n (hxs.trans hxt.symm)
  exact midpointAt_unique s hs (hst.symm ▸ ht)

theorem dyadicPoint_mem_wormhole {n : ℕ} (t : Position n) (j : BranchBit n) :
    dyadicPoint t∈wormholeSet n j ↔ midpointAt t j := by
  constructor
  · rintro ⟨u,hu,he⟩
    exact (dyadicPoint_injective n he) ▸ hu
  · exact fun h => ⟨t,h,rfl⟩

/-- Subdivision preserves each existing wormhole as a subset of
the continuous base interval. -/
theorem wormholeSet_old (n : ℕ) (j : BranchBit n) :
    wormholeSet (n+1) (oldBit n j)=wormholeSet n j := by
  ext x
  constructor
  · rintro ⟨t,ht,he⟩
    have hEven := old_midpoint_even n t j ht
    let u : Position n := ⟨t.val/2,by
      have hp : t.val<2^n*2+1 := by simpa only [pow_succ] using t.isLt
      omega⟩
    have hu : doublePosition n u=t := by
      apply Fin.ext
      change 2*(t.val/2)=t.val
      omega
    exact ⟨u,(old_midpoint_at_doubled n u j).mp (hu.symm ▸ ht),by
      rw [← dyadicPoint_double n u,hu,he]⟩
  · rintro ⟨u,hu,he⟩
    exact ⟨doublePosition n u,(old_midpoint_at_doubled n u j).mpr hu,
      (dyadicPoint_double n u).trans he⟩

/-- In the newborn square-step sheet, every base point can reach
a point where the new bit disappears within one refined edge
length. This is a statement for all points, not only vertices. -/
theorem nearby_newest_wormhole (n : ℕ) (h : IsBranchStep n) (x : RealPosition) :
    ∃ y∈wormholeSet (n+1) (newestBit n ((branchStep_iff_newBit n).mp h)),
      |x.val-y.val|≤radius (n+1) := by
  let N := 2^(n+1)
  let X := (N:ℝ)*x.val
  let q := min ⌊X⌋₊ (N-1)
  have hN : 0<N := by unfold N; positivity
  have hNR : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hX : 0≤X := mul_nonneg hNR.le x.property.1
  have hXN : X≤(N:ℝ) := by
    unfold X
    exact (mul_le_mul_of_nonneg_left x.property.2 hNR.le).trans_eq (mul_one _)
  have hq : (q:ℝ)≤X ∧ X≤(q:ℝ)+1 := by
    by_cases hm : ⌊X⌋₊≤N-1
    · dsimp [q]
      rw [min_eq_left hm]
      exact ⟨Nat.floor_le hX,(Nat.lt_floor_add_one _).le⟩
    · dsimp [q]
      rw [min_eq_right (by omega)]
      have hh : 1≤N := by omega
      rw [Nat.cast_sub hh,Nat.cast_one]
      constructor
      · have hf := Nat.floor_le hX
        have hle : (N:ℝ)≤(⌊X⌋₊:ℝ) := by exact_mod_cast (by omega : N≤⌊X⌋₊)
        linarith only [hf,hle]
      · linarith only [hXN]
  let t : Position (n+1) := ⟨if q%2=1 then q else q+1,by
    have hf : q≤N-1 := min_le_right _ _
    change (if q%2=1 then q else q+1)<N+1
    split <;> omega⟩
  have ht : t.val%2=1 := by
    change (if q%2=1 then q else q+1)%2=1
    split <;> omega
  have hd : |X-(t.val:ℝ)|≤1 := by
    rw [abs_le]
    by_cases hh : q%2=1
    · change -1≤X-(↑(if q%2=1 then q else q+1):ℝ) ∧ X-(↑(if q%2=1 then q else q+1):ℝ)≤1
      rw [if_pos hh]
      constructor <;> linarith only [hq.1,hq.2]
    · change -1≤X-(↑(if q%2=1 then q else q+1):ℝ) ∧ X-(↑(if q%2=1 then q else q+1):ℝ)≤1
      rw [if_neg hh]
      push_cast
      constructor <;> linarith only [hq.1,hq.2]
  refine ⟨dyadicPoint t,(dyadicPoint_mem_wormhole _ _).mpr
    ((newestBit_midpoint_iff_odd n h t).mpr ht),?_⟩
  have hr : radius (n+1)=1/(N:ℝ) := by
    unfold radius N
    push_cast
    rw [one_div,inv_pow,one_div]
  have hdy : (dyadicPoint t).val=(t.val:ℝ)/(N:ℝ) := by
    dsimp only [dyadicPoint,N]
    push_cast
    rfl
  rw [hdy]
  rw [hr]
  have he : x.val-(t.val:ℝ)/(N:ℝ)=(X-(t.val:ℝ))/(N:ℝ) := by
    unfold X
    field_simp
  rw [he,abs_div,abs_of_pos hNR]
  exact div_le_div_of_nonneg_right hd hNR.le

#print axioms wormholeSet_old
#print axioms nearby_newest_wormhole

end
end SparseBranching
