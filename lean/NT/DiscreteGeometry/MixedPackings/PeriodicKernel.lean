import NT.DiscreteGeometry.MixedPackings.PeriodicTrace

open Set Finset

namespace TSStack
noncomputable section

theorem dot3_smul_right (x y : R3) (c : ℝ) : dot3 x (c • y)=c*dot3 x y := by
  unfold dot3
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change x j*(c*y j)=c*(x j*y j)
  ring

theorem dot3_asReal_sub_left (w q : Z3) (u : R3) :
    dot3 (asReal (w-q)) u=dot3 (asReal w) u-dot3 (asReal q) u := by
  simp [dot3,asReal,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem basis_e_sum (x : Z3) : x=x 0 • e 0+x 1 • e 1+x 2 • e 2 := by
  funext i
  fin_cases i
  · change x 0 = x 0 * (e 0 0)+x 1*(e 1 0)+x 2*(e 2 0)
    simp [e,show (0:Fin 3)≠1 by decide,show (1:Fin 3)≠0 by decide,
      show (0:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,
      show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠1 by decide]
  · change x 1 = x 0 * (e 0 1)+x 1*(e 1 1)+x 2*(e 2 1)
    simp [e,show (0:Fin 3)≠1 by decide,show (1:Fin 3)≠0 by decide,
      show (0:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,
      show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠1 by decide]
  · change x 2 = x 0 * (e 0 2)+x 1*(e 1 2)+x 2*(e 2 2)
    simp [e,show (0:Fin 3)≠1 by decide,show (1:Fin 3)≠0 by decide,
      show (0:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,
      show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠1 by decide]

namespace PeriodicCell

variable {K G : Type*} [Fintype K] [Nonempty K] [Fintype G] [AddCommGroup G]
  (P : PeriodicCell K G)

def basisShift (j : Fin 3) : G := P.proj (e j)

theorem basisShift_generates :
    ∀ g : G, ∃ k : Z3, g=k 0 • P.basisShift 0+k 1 • P.basisShift 1+k 2 • P.basisShift 2 := by
  intro g
  obtain ⟨k,rfl⟩ := P.onto g
  refine ⟨k,?_⟩
  conv_lhs => rw [basis_e_sum k]
  simp only [basisShift,map_add,map_zsmul]

theorem horizontal_periodic_constant {A : Strain} {v : K→G→Point}
    (hf : P.FirstOrderFeasible A v) :
    ∀ i x, (v i x).1=(v i 0).1 := by
  have hT := P.firstOrder_trace_zero hf
  have hZero := (P.firstOrder_all_gains_zero hf).1
  intro i
  apply periodic_horizontal_constant P.basisShift (fun x => (v i x).1)
  · intro j
    exact ⟨addOrderOf (P.basisShift j),addOrderOf_pos _,addOrderOf_nsmul_eq_zero _⟩
  · exact P.basisShift_generates
  · intro j x
    have h := hZero i x (rootBasis j) (rootBasis_member j)
    rw [hGain,quad3_eq_zero_of_skew hT.2.2,zero_add,horizontalTarget,basisCoordinates_e] at h
    simpa only [dot4,zero_mul,add_zero,basisShift] using h
  · intro j k hjk x
    have hh := rootBasis_sub_member hjk
    have h := hZero i x (rootBasis j-rootBasis k) hh
    rw [hGain,quad3_eq_zero_of_skew hT.2.2,zero_add,horizontalTarget,
      basisCoordinates_sub (horizontalRoots_D3 (rootBasis_member j))
        (horizontalRoots_D3 (rootBasis_member k)),basisCoordinates_e,basisCoordinates_e,map_sub] at h
    simpa only [dot4,zero_mul,add_zero,basisShift] using h

theorem total_vertical_eq {A : Strain} {v : K→G→Point} (hf : P.FirstOrderFeasible A v) (i : K) :
    (total v (P.next i)).2=(total v i).2 := by
  have hh := P.scaledGapSum_formula A v i
  have ht := P.firstOrder_trace_zero hf
  have hZero := (P.firstOrder_all_gains_zero hf).2
  have he : P.scaledGapSum A v i=0 := by
    simp only [scaledGapSum,gapSum,hZero,Finset.sum_const_zero,zero_div]
  simp only [he,ht.1,ht.2.1,mul_zero,add_zero,zero_add] at hh
  linarith only [hh]

def horizontalRepresentative (v : K→G→Point) (i : K) : R3 := (v i 0).1

theorem total_horizontal {A : Strain} {v : K→G→Point} (hf : P.FirstOrderFeasible A v)
    (i : K) : (total v i).1=(Fintype.card G:ℝ) • horizontalRepresentative v i := by
  have h := P.horizontal_periodic_constant hf i
  calc
    (total v i).1=∑ x : G, (v i x).1 := map_sum (AddMonoidHom.fst R3 ℝ) _ _
    _ = ∑ _x : G, horizontalRepresentative v i := Finset.sum_congr rfl (fun x _ => h x)
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_smul_eq_nsmul]

/-- The cross-block symmetric strain is eliminated even when every
particle is allowed to relax over the whole periodic supercell. -/
theorem periodic_cross_skew {A : Strain} {v : K→G→Point} (hf : P.FirstOrderFeasible A v) :
    A.hv+A.vh=0 ∧ ∀ i, horizontalRepresentative v (P.next i)=horizontalRepresentative v i := by
  have hT := P.firstOrder_trace_zero hf
  have hEq := (P.firstOrder_all_gains_zero hf).2
  have hQ : 0 < (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  let c := A.hv+A.vh
  let a := horizontalRepresentative v
  have hStep (i : K) : (P.gap i).height • c+(a (P.next i)-a i)=0 := by
    apply gap_offsets_span (P.gap i)
    intro w hw
    obtain ⟨j,hj⟩ := (P.gap i).stepAt_surj hw
    have h := P.sum_vGain_per_offset A v i j
    simp only [hEq,Finset.sum_const_zero] at h
    rw [hj] at h
    unfold Strain.edgeForm dot4 at h
    rw [quad3_eq_zero_of_skew hT.2.2,hT.2.1,mul_zero,add_zero,zero_add] at h
    let hgt := (P.gap i).height
    let o := (P.gap i).horizontalOffset w
    change 0 = (Fintype.card G:ℝ)*(hgt*dot3 o c)+
      (dot3 o ((total v (P.next i)).1-(total v i).1) +
        hgt*((total v (P.next i)).2-(total v i).2)) at h
    rw [P.total_vertical_eq hf i,sub_self,mul_zero,add_zero,
      P.total_horizontal hf (P.next i),P.total_horizontal hf i,← smul_sub,dot3_smul_right] at h
    rw [dot3_add_right,dot3_smul_right]
    change hgt*dot3 o c+dot3 o (a (P.next i)-a i)=0
    have hh : (Fintype.card G:ℝ)*(hgt*dot3 o c+dot3 o (a (P.next i)-a i))=0 := by
      rw [mul_add]; exact h.symm
    exact (mul_eq_zero.mp hh).resolve_left hQ.ne'
  have hh (j : Fin 3) : c j=0 := by
    have hStep' (i : K) : (P.gap i).height*c j+(a (P.next i) j-a i j)=0 :=
      congrFun (hStep i) j
    have hh : (∑ i : K, ((P.gap i).height*c j+(a (P.next i) j-a i j)))=0 := by
      simp only [hStep',Finset.sum_const_zero]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,
      Equiv.sum_comp P.next (fun i => a i j),sub_self,add_zero] at hh
    have hH : 0 < ∑ i : K, (P.gap i).height :=
      Finset.sum_pos (fun i _ => zero_lt_one.trans_le (P.gap i).height_bounds.1) Finset.univ_nonempty
    exact (mul_eq_zero.mp hh).resolve_left hH.ne'
  have hc : c=0 := funext hh
  refine ⟨hc,fun i => ?_⟩
  have h := hStep i
  rw [hc,smul_zero,zero_add] at h
  exact sub_eq_zero.mp h

#print axioms periodic_cross_skew

end PeriodicCell
end
end TSStack
