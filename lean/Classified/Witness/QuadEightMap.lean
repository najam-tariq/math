module

public import Witness.QuadEightLabels
public import Witness.QuadIndex

@[expose] public section

open Matrix Equiv
namespace HS.AlmostSimple.Quadratic.Eight
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (Q : QuadraticForm K E) (σ : Bit ≃+* K)


def place (E : Type) [Zero E] (σ : Bit ≃+* K) (u : Pair) : Space K E 3 :=
  (σ ∘ u.1, σ ∘ u.2, 0)

omit [AddCommGroup E] [Module K E] in
theorem place_inj (E : Type) [Zero E] : Function.Injective (place E σ) := by
  intro u v he
  refine Prod.ext (funext fun i => σ.injective ?_) (funext fun i => σ.injective ?_)
  · exact congrArg (fun x : Space K E 3 => x.1 i) he
  exact congrArg (fun x : Space K E 3 => x.2.1 i) he

omit [Module K E] in
theorem place_sub (u v : Pair) : place E σ (u-v)=place E σ u-place E σ v := by
  ext <;> simp [place]

theorem place_smul (a : Bit) (u : Pair) : place E σ (a • u)=σ a • place E σ u := by
  ext <;> simp [place,smul_eq_mul]

theorem place_val (u : Pair) : form Q 3 (place E σ u)=σ (val u) := by
  simp [place,form_apply,val,dotProduct,map_sum]

theorem place_dot (u v : Pair) :
    QuadraticMap.polar (form Q 3) (place E σ u) (place E σ v)=σ (dot u v) := by
  simp [pairing,place,dot,dotProduct,map_sum]

def Acts (g : orth (form Q 3)) (p : Perm Label) :=
  ∀ i j, g.val (place E σ (edge i j))=place E σ (edge (p i) (p j))

theorem realize_swap (i j : Label) (hne : i≠j) : ∃ g, Acts Q σ g (swap i j) := by
  have ht : form Q 3 (place E σ (edge i j))=1 := by rw [place_val,edge_one _ _ hne,map_one]
  let g := reflect _ (ht.trans_ne one_ne_zero)
  have hg (k : Label) : g.val (place E σ (code k))=
      place E σ (code (swap i j k)-code (swap i j 0)) := by
    unfold g
    rw [reflect_apply,ht,inv_one,one_mul,place_dot,←affine_swap _ _ _ hne,place_sub,place_smul]
  refine ⟨g,fun k l => ?_⟩
  rw [edge,place_sub,map_sub,hg,hg,←place_sub,sub_sub_sub_cancel_right]
  rfl

theorem Acts.compose {g k : orth (form Q 3)} {p r : Perm Label}
    (hp : Acts Q σ g p) (hr : Acts Q σ k r) : Acts Q σ (g*k) (p*r) := by
  intro i j
  rw [act_mul,hr,hp]; rfl

theorem realize (p : Perm Label) : ∃ g, Acts Q σ g p := by
  refine p.swap_induction_on ⟨1,fun i j => rfl⟩ ?_
  rintro r i j hij ⟨k,hk⟩
  obtain ⟨g,hg⟩ := realize_swap Q σ i j hij
  exact ⟨_,Acts.compose Q σ hg hk⟩

theorem unique_perm {g : orth (form Q 3)} {p r : Perm Label}
    (hp : Acts Q σ g p) (hr : Acts Q σ g r) : p=r := by
  apply Equiv.ext
  intro i
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨k,hk,hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  have hh (l) (hl : l≠i) := recover _ _ _ _ (p.injective.ne hl.symm)
    (place_inj σ E ((hp i l).symm.trans (hr i l)))
  rcases hh j hj with e|e
  · exact e
  exact (hh k hk).resolve_right (fun a => hkj (r.injective (a.symm.trans e)))

#print axioms realize_swap
#print axioms realize
#print axioms unique_perm

end
end HS.AlmostSimple.Quadratic.Eight
