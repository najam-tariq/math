import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

open Finset
namespace SparseBranching

/-- The j-th sheet bit is introduced at level (j+1)². At level n
there are sqrt(n) bits, one for each positive square no greater than n. -/
abbrev BranchBit (n : ℕ) := Fin n.sqrt
abbrev Sheet (n : ℕ) := BranchBit n → Bool
abbrev Position (n : ℕ) := Fin (2^n+1)
abbrev Edges (n : ℕ) := Fin (2^n) × Sheet n

def bitLevel {n : ℕ} (j : BranchBit n) : ℕ := (j.val+1)^2

theorem bitLevel_le {n : ℕ} (j : BranchBit n) : bitLevel j≤n :=
  Nat.le_sqrt'.mp j.isLt

/-- At an odd midpoint newly created at the j-th branch level, the
two values of bit j are identified. All other sheet coordinates survive. -/
def midpointAt {n : ℕ} (t : Position n) (j : BranchBit n) : Prop :=
  ∃ q : ℕ, t.val=2^(n-bitLevel j)*(2*q+1)

private theorem dyadic_odd_exponent_unique {a b q r : ℕ}
    (h : 2^a*(2*q+1)=2^b*(2*r+1)) : a=b := by
  have hnot : ∀ {a b q r : ℕ},a<b →
      2^a*(2*q+1)≠2^b*(2*r+1) := by
    intro a b q r hab he
    have hb : b=a+((b-a-1)+1) := by omega
    nth_rw 1 [hb,pow_add,pow_succ'] at he
    rw [Nat.mul_assoc] at he
    have hh := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0<(2:ℕ)) a) he
    apply Nat.not_two_dvd_bit1 q
    exact ⟨2^(b-a-1)*(2*r+1),by rw [← Nat.mul_assoc]; exact hh⟩
  rcases lt_trichotomy a b with hab|hEq|hba
  · exact (hnot hab h).elim
  · exact hEq
  · exact (hnot hba h.symm).elim

theorem midpointAt_unique {n : ℕ} (t : Position n) {j k : BranchBit n}
    (hj : midpointAt t j) (hk : midpointAt t k) : j=k := by
  obtain ⟨q,hq⟩ := hj
  obtain ⟨r,hr⟩ := hk
  have he := dyadic_odd_exponent_unique (hq.symm.trans hr)
  have hlev : bitLevel j=bitLevel k := by
    have h₁ := bitLevel_le j
    have h₂ := bitLevel_le k
    omega
  apply Fin.ext
  unfold bitLevel at hlev
  by_contra hcon
  rcases lt_or_gt_of_ne hcon with hlt|hlt
  · have h := Nat.pow_lt_pow_left (Nat.succ_lt_succ hlt) (by decide : 2≠0)
    exact (ne_of_lt h) hlev
  · have h := Nat.pow_lt_pow_left (Nat.succ_lt_succ hlt) (by decide : 2≠0)
    exact (ne_of_lt h) hlev.symm

/-- A canonical representative of the quotient by the single bit
which can be forgotten at the given vertex. -/
noncomputable def normalizeSheet {n : ℕ} (t : Position n) (s : Sheet n) : Sheet n := by
  classical
  exact fun j => if midpointAt t j then false else s j

theorem normalizeSheet_apply_mid {n : ℕ} {t : Position n} (s : Sheet n) {j : BranchBit n}
    (h : midpointAt t j) : normalizeSheet t s j=false := by
  simp [normalizeSheet,h]

theorem normalizeSheet_apply_nonmid {n : ℕ} {t : Position n} (s : Sheet n) {j : BranchBit n}
    (h : ¬midpointAt t j) : normalizeSheet t s j=s j := by
  simp [normalizeSheet,h]

theorem normalizeSheet_idempotent {n : ℕ} (t : Position n) (s : Sheet n) :
    normalizeSheet t (normalizeSheet t s)=normalizeSheet t s := by
  funext j
  by_cases h : midpointAt t j <;> simp [normalizeSheet,h]

abbrev Vertex (n : ℕ) :=
  {v : Position n × Sheet n // normalizeSheet v.1 v.2=v.2}

noncomputable def makeVertex {n : ℕ} (t : Position n) (s : Sheet n) : Vertex n :=
  ⟨(t,normalizeSheet t s),normalizeSheet_idempotent t s⟩

noncomputable def leftEndpoint {n : ℕ} (e : Edges n) : Vertex n :=
  makeVertex ⟨e.1.val,by have := e.1.isLt; omega⟩ e.2

noncomputable def rightEndpoint {n : ℕ} (e : Edges n) : Vertex n :=
  makeVertex ⟨e.1.val+1,by have := e.1.isLt; omega⟩ e.2

theorem edges_card (n : ℕ) : Fintype.card (Edges n)=2^(n+n.sqrt) := by
  simp [Edges,Sheet,Fintype.card_prod,Fintype.card_bool,pow_add]

noncomputable def selectedBit {n : ℕ} (t : Position n) (s : Sheet n) : Bool := by
  classical
  exact if h : ∃ j,midpointAt t j then s (Classical.choose h) else false

theorem selectedBit_injective_on_fiber {n : ℕ} {t : Position n} {x y : Sheet n}
    (h : normalizeSheet t x=normalizeSheet t y) (hb : selectedBit t x=selectedBit t y) : x=y := by
  classical
  funext j
  by_cases hm : midpointAt t j
  · have he : ∃ i,midpointAt t i := ⟨j,hm⟩
    have hj := midpointAt_unique t (Classical.choose_spec he) hm
    simpa only [selectedBit,dif_pos he,hj] using hb
  · simpa only [normalizeSheet_apply_nonmid x hm,normalizeSheet_apply_nonmid y hm] using congrFun h j

abbrev Incident {n : ℕ} (v : Vertex n) :=
  {e : Edges n // leftEndpoint e=v ∨ rightEndpoint e=v}

noncomputable instance incidentFintype {n : ℕ} (v : Vertex n) : Fintype (Incident v) :=
  Fintype.ofFinite _

theorem incident_edges_card_bound {n : ℕ} (v : Vertex n) :
    Fintype.card (Incident v)≤4 := by
  classical
  let Inc := Incident v
  let side (e : Inc) : Bool := decide (leftEndpoint e.1=v)
  let f (e : Inc) := (side e,selectedBit v.val.1 e.1.2)
  have he : Function.Injective f := by
    intro a b hab
    have hs : side a=side b := congrArg Prod.fst hab
    have hb : selectedBit v.val.1 a.1.2=selectedBit v.val.1 b.1.2 := congrArg Prod.snd hab
    have endpoints (e : Inc) :
        (side e=true → e.1.1.val=v.val.1.val ∧ normalizeSheet v.val.1 e.1.2=v.val.2) ∧
        (side e=false → e.1.1.val+1=v.val.1.val ∧ normalizeSheet v.val.1 e.1.2=v.val.2) := by
      constructor
      · intro h
        have h' : leftEndpoint e.1=v := of_decide_eq_true h
        have ht : (⟨e.1.1.val,by have := e.1.1.isLt; omega⟩ : Position n)=v.val.1 :=
          congrArg (fun w : Vertex n => w.val.1) h'
        exact ⟨congrArg Fin.val ht, ht ▸ congrArg (fun w : Vertex n => w.val.2) h'⟩
      · intro h
        have h' : rightEndpoint e.1=v := e.2.resolve_left (of_decide_eq_false h)
        have ht : (⟨e.1.1.val+1,by have := e.1.1.isLt; omega⟩ : Position n)=v.val.1 :=
          congrArg (fun w : Vertex n => w.val.1) h'
        exact ⟨congrArg Fin.val ht, ht ▸ congrArg (fun w : Vertex n => w.val.2) h'⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      cases hh : side a with
      | false =>
        have ha := (endpoints a).2 hh
        have htt := (endpoints b).2 (hs.symm.trans hh)
        omega
      | true =>
        exact ((endpoints a).1 hh).1.trans (((endpoints b).1 (hs.symm.trans hh)).1.symm)
    · apply selectedBit_injective_on_fiber _ hb
      cases hh : side a with
      | false => exact ((endpoints a).2 hh).2.trans (((endpoints b).2 (hs.symm.trans hh)).2.symm)
      | true => exact ((endpoints a).1 hh).2.trans (((endpoints b).1 (hs.symm.trans hh)).2.symm)
  exact (Fintype.card_le_of_injective f he).trans (by decide)

theorem normalizeSheet_update_midpoint {n : ℕ} {t : Position n}
    (s : Sheet n) {j : BranchBit n} (h : midpointAt t j) (b : Bool) :
    normalizeSheet t (Function.update s j b)=normalizeSheet t s := by
  funext k
  by_cases hk : k=j
  · subst k
    rw [normalizeSheet_apply_mid _ h,normalizeSheet_apply_mid _ h]
  · by_cases hm : midpointAt t k
    · rw [normalizeSheet_apply_mid _ hm,normalizeSheet_apply_mid _ hm]
    · rw [normalizeSheet_apply_nonmid _ hm,normalizeSheet_apply_nonmid _ hm,Function.update_of_ne hk]

theorem midpointAt_not_adjacent {n : ℕ} {t u : Position n} {j : BranchBit n}
    (hstep : t.val+1=u.val) (h : midpointAt t j) : ¬midpointAt u j := by
  rintro ⟨r,hr⟩
  obtain ⟨q,hq⟩ := h
  let d := 2^(n-bitLevel j)
  have h₁ : t.val=2*(d*q)+d := by unfold d; rw [hq]; ring
  have h₂ : u.val=2*(d*r)+d := by unfold d; rw [hr]; ring
  omega

theorem edge_ne_endpoints {n : ℕ} (e : Edges n) : leftEndpoint e≠rightEndpoint e := by
  intro h
  have hh := congrArg (fun w : Vertex n => w.val.1.val) h
  change e.1.val=e.1.val+1 at hh
  omega

/-- There is at most one edge between any two canonically ordered
endpoints. Even when each endpoint erases a bit, they cannot erase
the same bit on adjacent coordinates. -/
theorem edge_endpoints_injective (n : ℕ) :
    Function.Injective (fun e : Edges n => (leftEndpoint e,rightEndpoint e)) := by
  rintro ⟨i,s⟩ ⟨j,u⟩ h
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  have hij : i=j := Fin.ext (congrArg (fun w : Vertex n => w.val.1.val) hl)
  subst j
  congr 1
  funext k
  let l : Position n := ⟨i.val,by have := i.isLt; omega⟩
  let r : Position n := ⟨i.val+1,by have := i.isLt; omega⟩
  by_cases hm : midpointAt l k
  · have hn := midpointAt_not_adjacent (t:=l) (u:=r) rfl hm
    have he : normalizeSheet r s=normalizeSheet r u :=
      congrArg (fun w : Vertex n => w.val.2) hr
    simpa only [normalizeSheet_apply_nonmid _ hn] using congrFun he k
  · have he : normalizeSheet l s=normalizeSheet l u :=
      congrArg (fun w : Vertex n => w.val.2) hl
    simpa only [normalizeSheet_apply_nonmid _ hm] using congrFun he k

/-- At an interior glued midpoint there are exactly four distinct
incident edges: the two choices of side times the two erased bits. -/
theorem midpoint_degree_four {n : ℕ} (t : Position n) (s : Sheet n)
    (h₀ : 0<t.val) (h₁ : t.val<2^n) {j : BranchBit n} (hj : midpointAt t j) :
    Fintype.card (Incident (makeVertex t s))=4 := by
  let idx (b : Bool) : Fin (2^n) := ⟨if b then t.val else t.val-1,by
    split <;> omega⟩
  let e (p : Bool×Bool) : Edges n := (idx p.1,Function.update s j p.2)
  have hLeft (b : Bool) : leftEndpoint (e (true,b))=makeVertex t s := by
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext (by simp [leftEndpoint,makeVertex,e,idx])
    · change normalizeSheet (⟨(idx true).val,_⟩ : Position n) (Function.update s j b)=_
      have he : (⟨(idx true).val,by have := (idx true).isLt; omega⟩ : Position n)=t :=
        Fin.ext (by simp [idx])
      rw [he,normalizeSheet_update_midpoint s hj b]
      rfl
  have hRight (b : Bool) : rightEndpoint (e (false,b))=makeVertex t s := by
    have he : (⟨(idx false).val+1,by have := (idx false).isLt; omega⟩ : Position n)=t := by
      apply Fin.ext
      simp [idx, Nat.sub_add_cancel (show 1≤t.val by omega)]
    apply Subtype.ext
    apply Prod.ext
    · exact he
    · change normalizeSheet (⟨(idx false).val+1,_⟩ : Position n) (Function.update s j b)=_
      rw [he,normalizeSheet_update_midpoint s hj b]
      rfl
  let F : Bool×Bool → Incident (makeVertex t s) := fun p => ⟨e p,by
    rcases p with ⟨x,y⟩
    cases x
    · exact Or.inr (hRight y)
    · exact Or.inl (hLeft y)⟩
  have hF : Function.Injective F := by
    intro a b hab
    have he : e a=e b := congrArg Subtype.val hab
    have hx : (idx a.1).val=(idx b.1).val := congrArg (fun x : Edges n => x.1.val) he
    have hy : Function.update s j a.2 j=Function.update s j b.2 j :=
      congrArg (fun x : Edges n => x.2 j) he
    apply Prod.ext
    · revert hx
      cases a.1 <;> cases b.1 <;> simp [idx] <;> omega
    · simpa only [Function.update_self] using hy
  have hall := Fintype.card_le_of_injective F hF
  have h4 : Fintype.card (Bool×Bool)=4 := by decide
  rw [h4] at hall
  exact le_antisymm (incident_edges_card_bound _) hall

/-- In the freshly branched graph, every odd dyadic vertex is the
new midpoint of an old edge, and has the four claimed arms. -/
theorem odd_position_at_square_degree_four (k : ℕ) (hk : 0<k)
    (t : Position (k^2)) (s : Sheet (k^2))
    (h : t.val % 2=1) : Fintype.card (Incident (makeVertex t s))=4 := by
  let j : BranchBit (k^2) := ⟨k-1,by rw [Nat.sqrt_eq']; omega⟩
  have hj : bitLevel j=k^2 := by
    unfold bitLevel
    change (k-1+1)^2=k^2
    rw [Nat.sub_add_cancel (show 1≤k by omega)]
  have hmid : midpointAt t j := by
    refine ⟨t.val/2,?_⟩
    rw [hj,Nat.sub_self,pow_zero,one_mul]
    omega
  have htop : t.val<2^(k^2) := by
    have ht := t.isLt
    by_contra! he
    have ht' : t.val=2^(k^2) := by omega
    have hpos : 0<k^2 := pow_pos hk _
    have hp : 2^(k^2)=2*(2^(k^2-1)) := by
      nth_rw 1 [← Nat.sub_add_cancel (show 1≤k^2 by omega),pow_succ']
    rw [ht',hp] at h
    omega
  exact midpoint_degree_four t s (by omega) htop hmid

#print axioms edges_card
#print axioms midpointAt_unique
#print axioms incident_edges_card_bound
#print axioms edge_endpoints_injective
#print axioms odd_position_at_square_degree_four
end SparseBranching
