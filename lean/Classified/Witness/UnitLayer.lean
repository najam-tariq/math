module

public import Witness.UnitWindow

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

variable {n d : ℕ} [CharP K 2] (W : Window K n d)
variable {α : Type} [MulAction (SU K n) α]

omit [CharP K 2] in
theorem step_join {g k : SU K n} {a b : Vec K d}
    (hg : step W.v (W.L a) g) (hk : step W.v (W.L b) k) :
    step W.v (W.L (a+b)) (g*k) := by
  rw [map_add]
  exact hg.mul hk W.null (W.perp _) (W.perp _)

theorem step_back {g : SU K n} {a : Vec K d} (hg : step W.v (W.L a) g) :
    step W.v (W.L a) g⁻¹ := hg.inv W.null (W.perp _)

theorem layer_count [Finite K] [Finite α] (h : FieldSize K 2) {x : α}
    (hx : toggle W.null • x≠x) :
    4^d*2 ≤ Nat.card (layer W x)*Nat.card {z // held W x z} := by
  classical
  choose f hf using (fun z => show ∃ g, step W.v (W.L z) g by
    obtain ⟨g,_,hg⟩ := shear_exists h (show pair W.v W.v=0 from W.null) (W.perp z)
    exact ⟨g,hg⟩)
  let A := Vec K d × Bool
  let g : A → SU K n := fun z => if z.2 then f z.1 * toggle W.null else f z.1
  have hg (z : A) : step W.v (W.L z.1) (g z) := by
    unfold g
    split
    · simpa only [add_zero] using (hf z.1).mul (toggle_step W.null) W.null (W.perp _) (right_zero _)
    exact hf z.1
  let p : A → layer W x := fun z => ⟨g z • x,z.1,g z,hg z,rfl⟩
  have uniq (a b : A) (he : p a=p b) (hab : a.1=b.1) : a=b := by
    have eq : g a • x=g b • x := congrArg Subtype.val he
    rcases a with ⟨a,i⟩
    rcases b with ⟨b,j⟩
    change a=b at hab
    subst b
    cases i <;> cases j <;> first | rfl | simp [g,mul_smul] at eq
    · exact (hx (eq.symm)).elim
    exact (hx eq).elim
  letI := Fintype.ofFinite (layer W x)
  have hb (y : layer W x) : Nat.card {z // p z=y} ≤ Nat.card {z // held W x z} := by
    cases isEmpty_or_nonempty {z // p z=y} with
    | inl he => simp
    | inr he =>
      obtain ⟨⟨a,ha⟩⟩ := he
      let j : {z // p z=y} → {z // held W x z} := fun z =>
        ⟨a.1+z.val.1,_,step_join W (step_back W (hg a)) (hg z.val),by
          have ht : g z.val • x=g a • x := congrArg Subtype.val (z.property.trans ha.symm)
          rw [mul_smul,ht,inv_smul_smul]⟩
      exact Nat.card_le_card_of_injective j (fun b c he => Subtype.ext (uniq _ _
        (b.property.trans c.property.symm) (add_left_cancel (congrArg Subtype.val he))))
  have hs : Nat.card A=4^d*2 := by
    rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,h.card,show Nat.card Bool=2 by
      rw [Nat.card_eq_fintype_card]; decide]
    rfl
  rw [←hs,Nat.card_congr (Equiv.sigmaFiberEquiv p).symm,Nat.card_sigma,
    Nat.card_eq_fintype_card (α:=layer W x)]
  exact (Finset.sum_le_sum (fun b _ => hb b)).trans_eq (by simp)

theorem layer_min [Finite K] [Finite α] (h : FieldSize K 2) {x : α}
    (hx : toggle W.null • x≠x) : 2^(d+1)≤Nat.card (layer W x) := by
  have he := (layer_count W h hx).trans (Nat.mul_le_mul_left _ (held_count W h hx))
  rw [show (4:ℕ)=2^2 by decide,←pow_mul,mul_comm 2,pow_mul,pow_two,
    Nat.mul_right_comm] at he
  rw [pow_succ]
  exact Nat.le_of_mul_le_mul_right he (by positivity)

theorem moved [Finite K] (h : FieldSize K 2) (hn : 3≤n)
    (β : Type) [MulAction (PSU K n) β] [FaithfulSMul (PSU K n) β] :
    ∃ x : β, π K n (toggle W.null) • x≠x := by
  by_contra! he
  have ht : π K n (toggle W.null)=1 :=
    FaithfulSMul.eq_of_smul_eq_smul fun x => (he x).trans (one_smul _ x).symm
  let a : Parameter K := Multiplicative.ofAdd ⟨1,by change star (1:K)= -1; rw [star_one,CharTwo.neg_eq]⟩
  have hh : a=1 := root_inj h hn W.null W.ne (ht.trans (map_one _).symm)
  exact one_ne_zero (α:=K) (congrArg par hh)

#print axioms layer_min
#print axioms moved

end
end HS.AlmostSimple.Hermitian
