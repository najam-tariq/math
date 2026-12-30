import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveMovingArcExclusion
import Mathlib.Data.Int.Interval

namespace AutonomousStrange.BaseProjective

open Set
open scoped BigOperators
noncomputable section

/-- Integer shifts that bring a given union of four arcs close to
itself. The finite enclosing range is part of this definition. -/
def arcBadShiftBlock (J : InitialArcLabel→Set UnitAddCircle)
    (ω : UnitAddCircle) (R : ℝ) (p q : ℤ) : Finset ℤ := by
  classical
  exact (Finset.Icc p q).filter (fun k =>
    ∃ x∈(⋃ i,J i), ∃ y∈(⋃ i,J i), dist y (x+k • ω) ≤ R)

/-- Every subblock of length L+1 contains at most four forbidden
shifts. Two shifts in the same block hitting the same labelled
component would contradict the known self separation. -/
theorem arcBadShiftBlock_card (J : InitialArcLabel→Set UnitAddCircle)
    (ω : UnitAddCircle) (R W δ : ℝ) (L : ℕ)
    (hW : ∀ i, ∀ x∈J i, ∀ y∈J i, dist x y ≤ W)
    (hgap : 2*R+W ≤ δ)
    (hret : ∀ n : ℕ, 0 < n → n ≤ L →
      ∀ x∈(⋃ i,J i), ∀ y∈(⋃ i,J i), δ < dist y (x+(n:ℤ) • ω))
    (p q : ℤ) :
    (arcBadShiftBlock J ω R p q).card ≤ 4*((q-p).toNat/(L+1)+1) := by
  classical
  let I := ⋃ i, J i
  let S := arcBadShiftBlock J ω R p q
  let D := L+1
  let T := Finset.range ((q-p).toNat/D+1) ×ˢ (Finset.univ : Finset InitialArcLabel)
  have hmem (k : ℤ) (hk : k∈S) :
      k∈Finset.Icc p q ∧ ∃ x∈I, ∃ y∈I, dist y (x+k • ω) ≤ R :=
    Finset.mem_filter.mp hk
  have hw (k : ℤ) (hk : k∈S) : ∃ i, ∃ x∈I, ∃ y∈J i, dist y (x+k • ω) ≤ R := by
    obtain ⟨x,hx,y,hy,hd⟩ := (hmem k hk).2
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact ⟨i,x,hx,y,hi,hd⟩
  let tag (k : ℤ) : InitialArcLabel := if h : k∈S then (hw k h).choose else (false,false)
  have htag (k : ℤ) (hk : k∈S) : ∃ x∈I, ∃ y∈J (tag k), dist y (x+k • ω) ≤ R := by
    simpa only [tag,dif_pos hk] using (hw k hk).choose_spec
  let block (k : ℤ) : ℕ := (k-p).toNat/D
  let f (k : ℤ) : ℕ×InitialArcLabel := (block k,tag k)
  have hmap : MapsTo f (↑S : Set ℤ) (↑T : Set (ℕ×InitialArcLabel)) := by
    intro k hk
    have hki := Finset.mem_Icc.mp (hmem k hk).1
    have hmono : (k-p).toNat ≤ (q-p).toNat := by omega
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hmono)),Finset.mem_univ _⟩
  have hsep (k j : ℤ) (hk : k∈S) (hj : j∈S) (hkj : k < j)
      (hSame : f k=f j) : False := by
    have hbk := Finset.mem_Icc.mp (hmem k hk).1
    have hbj := Finset.mem_Icc.mp (hmem j hj).1
    have hBlock : (k-p).toNat/D=(j-p).toNat/D := congrArg Prod.fst hSame
    have hTag : tag k=tag j := congrArg Prod.snd hSame
    have hkCast : ((k-p).toNat:ℤ)=k-p := Int.toNat_of_nonneg (by omega)
    have hjCast : ((j-p).toNat:ℤ)=j-p := Int.toNat_of_nonneg (by omega)
    have hLow := Nat.div_mul_le_self (k-p).toNat D
    have hHigh : (j-p).toNat < ((k-p).toNat/D+1)*D := by
      apply (Nat.div_lt_iff_lt_mul (by dsimp [D]; omega)).mp
      rw [← hBlock]
      omega
    have he : ((k-p).toNat/D+1)*D=(k-p).toNat/D*D+D := by ring
    rw [he] at hHigh
    have hSpan : (j-p).toNat < (k-p).toNat+D := by omega
    let n := (j-k).toNat
    have hn : (n:ℤ)=j-k := Int.toNat_of_nonneg (by omega)
    have hn₀ : 0 < n := by omega
    have hnL : n ≤ L := by dsimp [D] at hSpan; omega
    obtain ⟨x,hx,y,hy,hd⟩ := htag k hk
    obtain ⟨x',hx',y',hy',hd'⟩ := htag j hj
    have hyy : dist y y' ≤ W := hW (tag k) _ hy _ (by rwa [hTag])
    have hshift : (x'+(n:ℤ) • ω)+k • ω=x'+j • ω := by
      rw [add_assoc,← add_zsmul,hn,sub_add_cancel]
    have hdist : dist x (x'+(n:ℤ) • ω)=dist (x+k • ω) (x'+j • ω) := by
      rw [← hshift,dist_add_right]
    have h₁ : dist (x+k • ω) y ≤ R := by rwa [dist_comm]
    have h₂ := dist_triangle (x+k • ω) y (x'+j • ω)
    have h₃ := dist_triangle y y' (x'+j • ω)
    have hbad := hret n hn₀ hnL x' hx' x hx
    rw [hdist] at hbad
    linarith only [hbad,h₁,h₂,h₃,hd',hyy,hgap]
  have hinj : (↑S : Set ℤ).InjOn f := by
    intro k hk j hj he
    rcases lt_trichotomy k j with hh | hh | hh
    · exact (hsep k j hk hj hh he).elim
    · exact hh
    · exact (hsep j k hj hk hh he.symm).elim
  have hcount := Finset.card_le_card_of_injOn f hmap hinj
  simpa only [T,S,D,Finset.card_product,Finset.card_range,Finset.card_univ,
    InitialArcLabel,Fintype.card_prod,Fintype.card_bool,mul_comm _ (4:ℕ)] using hcount

#print axioms arcBadShiftBlock_card

end
end AutonomousStrange.BaseProjective
