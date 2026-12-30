module

public import Witness.UnitCenter

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open Matrix
variable {n q : ℕ}

abbrev Circle (K : Type) [Field K] (q : ℕ) := (powMonoidHom (q+1) : Kˣ →* Kˣ).ker
abbrev Scalars (K : Type) [Field K] (q n : ℕ) :=
  (powMonoidHom n : Circle K q →* Circle K q).ker

def embed (h : FieldSize K q) (z : Scalars K q n) : Subgroup.center (SU K n) := by
  let a := z.val.val.val
  have hn : norm a=1 := by
    rw [norm_pow h]
    exact congrArg Units.val (show z.val.val^(q+1)=1 from z.val.property)
  have hd : a^n=1 := by
    have hh : z.val^n=1 := z.property
    exact congrArg (fun u : Circle K q => u.val.val) hh
  let g : SU K n := ⟨diagonal (fun _ => a),diag_mem _ (fun _ => hn),by
    change (diagonal (fun _ : Fin n => a)).det=1
    simpa [det_diagonal] using hd⟩
  refine ⟨g,Subgroup.mem_center_iff.mpr ?_⟩
  intro x
  apply Subtype.ext
  change x.val*diagonal (fun _ => a)=diagonal (fun _ => a)*x.val
  ext i j
  rw [mul_diagonal,diagonal_mul,mul_comm]

theorem center_card [Finite K] (h : FieldSize K q) (hn : 3≤n) :
    Nat.card (Subgroup.center (SU K n))=Nat.gcd (q+1) n := by
  have hi : Function.Injective (embed (n:=n) h) := by
    intro x y he
    let i : Fin n := ⟨0,by omega⟩
    have hh := congrArg (fun z : Subgroup.center (SU K n) => z.val.val i i) he
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    simpa [embed] using hh
  have hs : Function.Surjective (embed (n:=n) h) := by
    rintro ⟨g,hg⟩
    obtain ⟨a,ha,hb,he⟩ := center_scalar h hn hg
    have ha0 : a≠0 := by intro e; simp [norm,e] at ha
    let b := Units.mk0 a ha0
    let c : Circle K q := ⟨b,Units.ext ((norm_pow h a).symm.trans ha : a^(q+1)=1)⟩
    exact ⟨⟨c,Subtype.ext (Units.ext hb)⟩,Subtype.ext (Subtype.ext he.symm)⟩
  rw [←Nat.card_congr (Equiv.ofBijective _ ⟨hi,hs⟩),Scalars,IsCyclic.card_powMonoidHom_ker,
    kernel_size h]

theorem projective_card [Finite K] (h : FieldSize K q) (hn : 3≤n) :
    ((q:ℤ)+1)*(Nat.card (PSU K n) * (Nat.gcd (q+1) n : ℤ)) =
      ∏ i∈Finset.range n, (q:ℤ)^i*(q^(i+1)-(-1)^(i+1)) := by
  have he := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SU K n))
  rw [center_card h hn] at he
  rw [←Nat.cast_mul,PSU,←he]
  cases n with
  | zero => omega
  | succ n => exact special_card h n

#print axioms center_card
#print axioms projective_card

end
end HS.AlmostSimple.Hermitian
