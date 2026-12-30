module

public import Witness.UnitCircle

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n d q p : ℕ} {v w z : Vec K n}

def phaseAt (i : Fin d) (b : K) (a : Vec K d) : Vec K d :=
  fun j => if j=i then b*a j else a j

theorem phase_val (i : Fin d) (b : K) (a : Vec K d) :
    (skewForm a (phaseAt i b a)).val=(star b-b)*norm (a i) := by
  change pair (phaseAt i b a) a-pair a (phaseAt i b a)=_
  unfold pair dotProduct
  rw [←Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp only [Pi.star_apply,phaseAt,ite_true,StarMul.star_mul,norm]
    ring
  · intro j _ hj
    simp [phaseAt,hj]
  simp

theorem scalar_norm (c : K) (hc : norm c=1) (j : ℕ) : norm (c^j)=1 := by
  rw [norm,star_pow,←mul_pow,show star c*c=1 from hc,one_pow]

theorem phase_matrix (h : FieldSize K q) {l : ℕ} (hl : q+1∣l*(d+2)+1)
    {r b : K} (hr : norm r= -1) (hb : norm b=1) (i : Fin d) (a : Vec K d) :
    let W := frame hr d
    ∃ g : SU K (d+2), ∃ c : K, g.val *ᵥ W.v=c • W.v ∧
      star c • (g.val *ᵥ W.L a)=W.L (phaseAt i b a) ∧ norm c=1 := by
  let c := b^l
  have hc : norm c=1 := scalar_norm b hb l
  let u : Vec K (d+2) := Fin.cons 1 (Fin.cons 1 (fun j => if j=i then b else 1))
  have hu (j : Fin (d+2)) : norm (u j)=1 := by
    cases j using Fin.cases
    · simp [u,norm]
    rename_i j
    cases j using Fin.cases
    · simp [u,norm]
    simp only [u,Fin.cons_succ]
    split
    · exact hb
    simp [norm]
  have hd : (c • diagonal u).det=1 := by
    have he : (diagonal u).det=b := by simp [det_diagonal,u,Fin.prod_univ_succ]
    rw [det_smul,he,Fintype.card_fin,show c=b^l from rfl,←pow_mul,←pow_succ]
    obtain ⟨m,hm⟩ := hl
    rw [hm,pow_mul,←norm_pow h,hb,one_pow]
  have hm : c • diagonal u ∈ U K (d+2) := by
    rw [mem_unitaryGroup_iff',star_smul,Matrix.smul_mul,Matrix.mul_smul,
      mem_unitaryGroup_iff'.mp (diag_mem _ hu),smul_smul,show star c*c=1 from hc,one_smul]
  refine ⟨⟨_,hm,hd⟩,c,?_,?_,hc⟩
  · rw [smul_mulVec]
    congr 1
    funext j
    rw [mulVec_diagonal]
    cases j using Fin.cases
    · simp [u,frame]
    rename_i j
    cases j using Fin.cases <;> simp [u,frame]
  rw [smul_mulVec,smul_smul,show star c*c=1 from hc,one_smul]
  funext j
  rw [mulVec_diagonal]
  cases j using Fin.cases
  · simp [u,frame,skip]
  rename_i j
  cases j using Fin.cases <;> simp [u,frame,skip,phaseAt,ite_mul]

theorem phase_break [Finite K] (h : FieldSize K q) {l : ℕ} (hl : q+1∣l*(d+2)+1)
    {r : K} (hr : norm r= -1) : Breaker (frame hr d) := by
  intro M hm a ha
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  obtain ⟨b,hb,hx⟩ := choose_phase h M hm (norm_ne (show a i≠0 from hi))
    (fun b => skewForm a (phaseAt i b a)) (fun b => phase_val i b a)
  obtain ⟨g,c,hg,he,hc⟩ := phase_matrix h hl hr hb i a
  exact ⟨g,c,_,hg,he,Or.inl hc,hx⟩

#print axioms phase_break

end
end HS.AlmostSimple.Hermitian
