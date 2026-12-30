import NT.DiscreteGeometry.MixedPackings.Euclidean

namespace TSStack
noncomputable section

theorem twoSidedSum_rebase {G : Type*} [AddCommGroup G] (f : ℤ→G) (k j : ℤ) :
    twoSidedSum f (k+j) = twoSidedSum f k+twoSidedSum (fun i => f (k+i)) j := by
  induction j using Int.induction_on with
  | zero => rw [add_zero,twoSidedSum_zero,add_zero]
  | succ j ih =>
    rw [← add_assoc,twoSidedSum_succ,ih,twoSidedSum_succ]
    abel
  | pred j ih =>
    have e : k+(-((j:ℤ))-1)+1 = k+(-((j:ℤ))) := by omega
    have he := twoSidedSum_succ f (k+(-((j:ℤ))-1))
    have hf := twoSidedSum_succ (fun i => f (k+i)) (-((j:ℤ))-1)
    rw [e,ih] at he
    rw [sub_add_cancel] at hf
    refine add_right_cancel (b := f (k+(-((j:ℤ))-1))) (he.symm.trans ?_)
    rw [hf]
    abel

/-- Relabel the same mixed stack at an arbitrary layer. Both the
vertical phase and the horizontal registry must be rebased. -/
def Stacking.rebase (S : Stacking) (k : ℤ) : Stacking where
  mark := fun j => S.mark (k+j)
  verticalOrigin := S.vertical k
  horizontalOrigin := S.horizontal k

theorem Stacking.rebase_vertical (S : Stacking) (k j : ℤ) :
    (S.rebase k).vertical j = S.vertical (k+j) := by
  change (S.verticalOrigin+twoSidedSum (fun i => (S.mark i).height) k)+
    twoSidedSum (fun i => (S.mark (k+i)).height) j =
      S.verticalOrigin+twoSidedSum (fun i => (S.mark i).height) (k+j)
  rw [twoSidedSum_rebase]
  abel

theorem Stacking.rebase_horizontal (S : Stacking) (k j : ℤ) :
    (S.rebase k).horizontal j = S.horizontal (k+j) := by
  change (S.horizontalOrigin+twoSidedSum (fun i => (S.mark i).shift) k)+
    twoSidedSum (fun i => (S.mark (k+i)).shift) j =
      S.horizontalOrigin+twoSidedSum (fun i => (S.mark i).shift) (k+j)
  rw [twoSidedSum_rebase]
  abel

theorem Stacking.rebase_center (S : Stacking) (k : ℤ) (p : Index) :
    (S.rebase k).center p = S.center (k+p.1,p.2) := by
  simp [Stacking.center,Stacking.rebase_vertical,Stacking.rebase_horizontal]

theorem Stacking.rebase_same_centers (S : Stacking) (k : ℤ) :
    (S.rebase k).euclideanCenters=S.euclideanCenters := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨(k+p.1,p.2),congrArg toEuclidean (S.rebase_center k p).symm⟩
  · rintro ⟨p,rfl⟩
    refine ⟨(p.1-k,p.2),?_⟩
    change toEuclidean ((S.rebase k).center (p.1-k,p.2))=_
    rw [S.rebase_center,show k+(p.1-k)=p.1 by omega]
    rfl

#print axioms Stacking.rebase_same_centers

end
end TSStack
