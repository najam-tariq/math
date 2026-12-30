import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveClosedParentObstruction
import NT.DynamicalSystems.AutonomousAttractor.TwoLevelExcursions

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

/-- The phase marking a step is the forward input, including when
the orbit is followed in the inverse direction. -/
def markedPhase (p : Parameter) (z : Torus) (inverse : Bool) (k : ℕ) : UnitAddCircle :=
  if inverse then backPhaseOrbit p z.1 (k+1) else phaseOrbit p z.1 k

theorem markedPhase_forward_shift (p : Parameter) (z : Torus) (i j : ℕ) :
    markedPhase p z false j=markedPhase p z false i+((j:ℤ)-(i:ℤ)) • (p.1:UnitAddCircle) := by
  let ω := (p.1:UnitAddCircle)
  change z.1+j • ω=(z.1+i • ω)+((j:ℤ)-(i:ℤ)) • ω
  rw [sub_zsmul,natCast_zsmul,natCast_zsmul]
  abel

theorem markedPhase_backward_shift (p : Parameter) (z : Torus) (i j : ℕ) :
    markedPhase p z true j=markedPhase p z true i+((i:ℤ)-(j:ℤ)) • (p.1:UnitAddCircle) := by
  let ω := (p.1:UnitAddCircle)
  change z.1-(j+1) • ω=(z.1-(i+1) • ω)+((i:ℤ)-(j:ℤ)) • ω
  rw [sub_zsmul,natCast_zsmul,natCast_zsmul,succ_nsmul,succ_nsmul]
  abel

theorem markedPhase_spaced (p : Parameter) (z : Torus) (inverse : Bool) (J : Set UnitAddCircle)
    (D : ℕ) (hNR : ∀ n : ℕ, 0 < n → n ≤ D →
      ∀ x∈J, ∀ y∈J, y≠x+(n:ℤ) • (p.1:UnitAddCircle))
    {i j : ℕ} (hij : i < j) (hi : markedPhase p z inverse i∈J)
    (hj : markedPhase p z inverse j∈J) :
    i+(D+1) ≤ j := by
  by_contra! hshort
  have hdiff : 0 < j-i := by omega
  have hbound : j-i ≤ D := by omega
  have he : ((j-i:ℕ):ℤ)=(j:ℤ)-(i:ℤ) := by omega
  cases inverse
  · exact hNR (j-i) hdiff hbound _ hi _ hj (by rw [he]; exact markedPhase_forward_shift p z i j)
  · exact hNR (j-i) hdiff hbound _ hj _ hi (by rw [he]; exact markedPhase_backward_shift p z j i)

private theorem shift_from_earlier (p : Parameter) (z : Torus) (i j : ℕ) (k s : ℤ)
    (h : (j:ℤ)-(i:ℤ)+k=s) :
    markedPhase p z false j+k • (p.1:UnitAddCircle)=
      markedPhase p z false i+s • (p.1:UnitAddCircle) := by
  rw [markedPhase_forward_shift p z i j,add_assoc,← add_zsmul,h]

private theorem shift_from_later (p : Parameter) (z : Torus) (i j : ℕ) (k s : ℤ)
    (h : (i:ℤ)-(j:ℤ)+k=s) :
    markedPhase p z true j+k • (p.1:UnitAddCircle)=
      markedPhase p z true i+s • (p.1:UnitAddCircle) := by
  rw [markedPhase_backward_shift p z i j,add_assoc,← add_zsmul,h]

/-- At a higher mark the mixed gap protects two windows centered
m steps before and m steps after it, with radius M. The formulas
are identical in the inverse convention. -/
theorem markedPhase_mixed_protection (p : Parameter) (z : Torus) (inverse : Bool)
    {J I : Set UnitAddCircle} (M m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hg : mixedSeedGap J I (p.1:UnitAddCircle) M m ε)
    {i j : ℕ} (hi : markedPhase p z inverse i∈J) (hj : markedPhase p z inverse j∈I) :
    (j+m ≤ i+M → i ≤ j+m+M → False) ∧
    (j ≤ i+m+M → i+m ≤ j+M → False) := by
  cases inverse
  · constructor
    · intro hj₁ hj₂
      let k : ℤ := (i:ℤ)+1-(m:ℤ)-(j:ℤ)
      have hk : k∈Icc (1-(M:ℤ)) ((M:ℤ)+1) := ⟨by dsimp [k]; omega,by dsimp [k]; omega⟩
      have hd := (hg k hk _ hi _ hj).2
      rw [shift_from_earlier p z i j k (1-(m:ℤ)) (by dsimp [k]; omega),dist_self] at hd
      exact hε.not_ge hd.le
    · intro hj₁ hj₂
      let k : ℤ := (i:ℤ)+(m:ℤ)+1-(j:ℤ)
      have hk : k∈Icc (1-(M:ℤ)) ((M:ℤ)+1) := ⟨by dsimp [k]; omega,by dsimp [k]; omega⟩
      have hd := (hg k hk _ hi _ hj).1
      rw [shift_from_earlier p z i j k ((m:ℤ)+1) (by dsimp [k]; omega),dist_self] at hd
      exact hε.not_ge hd.le
  · constructor
    · intro hj₁ hj₂
      let k : ℤ := (m:ℤ)+1-(i:ℤ)+(j:ℤ)
      have hk : k∈Icc (1-(M:ℤ)) ((M:ℤ)+1) := ⟨by dsimp [k]; omega,by dsimp [k]; omega⟩
      have hd := (hg k hk _ hi _ hj).1
      rw [shift_from_later p z i j k ((m:ℤ)+1) (by dsimp [k]; omega),dist_self] at hd
      exact hε.not_ge hd.le
    · intro hj₁ hj₂
      let k : ℤ := 1-(m:ℤ)-(i:ℤ)+(j:ℤ)
      have hk : k∈Icc (1-(M:ℤ)) ((M:ℤ)+1) := ⟨by dsimp [k]; omega,by dsimp [k]; omega⟩
      have hd := (hg k hk _ hi _ hj).2
      rw [shift_from_later p z i j k (1-(m:ℤ)) (by dsimp [k]; omega),dist_self] at hd
      exact hε.not_ge hd.le

#print axioms markedPhase_spaced
#print axioms markedPhase_mixed_protection

end
end AutonomousStrange.BaseProjective
