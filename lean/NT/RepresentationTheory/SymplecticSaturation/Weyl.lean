import NT.RepresentationTheory.SymplecticSaturation.Arithmetic

namespace KTSymplectic
open Finset
set_option maxHeartbeats 1200000

def chamber (x : Weight) : Prop :=
  0<x.d ∧ x.d<x.c ∧ x.c<x.b ∧ x.b<x.a

theorem shifted_chamber (x : Weight) (h : dominant x) : chamber (x+rho) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  unfold chamber
  simp only [rho,V4.add_a,V4.add_b,V4.add_c,V4.add_d]
  omega

theorem chamber_pos_get (x : Weight) (h : chamber x) {i : ℕ} (hi : i<4) :
    0<x.get i := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  interval_cases i <;> simp [V4.get] <;> omega

theorem chamber_order (x : Weight) (h : chamber x) {i j : ℕ}
    (hi : i<4) (hj : j<4) : x.get j<x.get i ↔ i<j := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  interval_cases i <;> interval_cases j <;> simp [V4.get] <;> omega

def entry (p : List ℕ) (i : ℕ) : ℕ := p[i]?.getD 0

/-- The executable lists enumerate every signed permutation exactly once. -/
theorem permutations_exact :
    permutations4.Nodup ∧
    ∀ i j k l : Fin 4, [i.val,j.val,k.val,l.val]∈permutations4 ↔
      i≠j ∧ i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧ k≠l := by decide +kernel

theorem masks_exact : masks.Nodup ∧ ∀ n : ℕ, n∈masks ↔ n<16 := by
  refine ⟨by decide +kernel,?_⟩
  have hm : masks=List.range 16 := by decide +kernel
  simp [hm]

theorem all_four_bit_patterns :
    ∀ a b c d : Bool, ∃ n : Fin 16,
      n.val.testBit 0=a ∧ n.val.testBit 1=b ∧ n.val.testBit 2=c ∧ n.val.testBit 3=d :=
  by decide +kernel

theorem longest_action (x : Weight) :
    signedPerm [0,1,2,3] 15 x=x.map (-·) := by
  have h₁ : (15:ℕ).testBit 1 = true := by decide
  have h₂ : (15:ℕ).testBit 2 = true := by decide
  have h₃ : (15:ℕ).testBit 3 = true := by decide
  apply V4.ext4 <;> simp [signedPerm,V4.map,V4.get,h₁,h₂,h₃]

theorem permutation_bounds (p : List ℕ) (hp : p∈permutations4) :
    entry p 0<4 ∧ entry p 1<4 ∧ entry p 2<4 ∧ entry p 3<4 := by
  have h : permutations4.all (fun p => decide
    (entry p 0<4 ∧ entry p 1<4 ∧ entry p 2<4 ∧ entry p 3<4)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem permutation_increasing (p : List ℕ) (hp : p∈permutations4) :
    (entry p 0<entry p 1 ∧ entry p 1<entry p 2 ∧ entry p 2<entry p 3) →
      p=[0,1,2,3] := by
  have h : permutations4.all (fun p => decide
    ((entry p 0<entry p 1 ∧ entry p 1<entry p 2 ∧ entry p 2<entry p 3) → p=[0,1,2,3]))=true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem mask_positive (m : ℕ) (hm : m∈masks)
    (hz : m.testBit 0=false ∧ m.testBit 1=false ∧ m.testBit 2=false ∧ m.testBit 3=false) :
    m=0 := by
  have H : masks.all (fun m => decide
      ((m.testBit 0=false ∧ m.testBit 1=false ∧ m.testBit 2=false ∧ m.testBit 3=false) → m=0))=true :=
    by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp H m hm)) hz

theorem perm_membership (w : List Nat×Nat) (h : w∈weylTerms) :
    w.1∈permutations4 ∧ w.2∈masks := by
  unfold weylTerms at h
  obtain ⟨p,hp,hq⟩ := List.mem_flatMap.1 h
  obtain ⟨m,hm,he⟩ := List.mem_map.1 hq
  subst w
  exact ⟨hp,hm⟩

theorem signed_get (p : List Nat) (m : Nat) (x : Weight) {i : Nat} (hi : i<4) :
    (signedPerm p m x).get i = (if m.testBit i then -1 else 1)*x.get (entry p i) := by
  interval_cases i <;> rfl

def identityTerm : List Nat × Nat := ([0,1,2,3],0)

theorem only_dominant (w : List Nat×Nat) (hw : w∈weylTerms)
    (x : Weight) (hx : chamber x) (hy : chamber (signedPerm w.1 w.2 x)) :
    w=identityTerm := by
  obtain ⟨p,m⟩ := w
  obtain ⟨hp,hm⟩ := perm_membership (p,m) hw
  obtain ⟨h₀,h₁,h₂,h₃⟩ := permutation_bounds p hp
  have hsource (i : ℕ) (hi : i<4) : entry p i<4 := by interval_cases i <;> assumption
  have hmask (i : ℕ) (hi : i<4) : m.testBit i=false := by
    have hp' := chamber_pos_get x hx (hsource i hi)
    have hy' := chamber_pos_get _ hy hi
    rw [signed_get p m x hi] at hy'
    cases hm' : m.testBit i
    · rfl
    · simp [hm'] at hy'
      linarith
  have hm0 := mask_positive m hm ⟨hmask 0 (by decide),hmask 1 (by decide),
    hmask 2 (by decide),hmask 3 (by decide)⟩
  have hg (i : ℕ) (hi : i<4) : (signedPerm p m x).get i=x.get (entry p i) := by
    simp only [signed_get p m x hi,hmask i hi,Bool.false_eq_true,if_false,one_mul]
  have hlt (i j : ℕ) (hi : i<4) (hj : j<4) (hij : i<j) : entry p i<entry p j := by
    have h := (chamber_order _ hy hi hj).2 hij
    rw [hg j hj,hg i hi] at h
    exact (chamber_order x hx (hsource _ hi) (hsource _ hj)).1 h
  have hEq := permutation_increasing p hp ⟨hlt 0 1 (by decide) (by decide) (by decide),
    hlt 1 2 (by decide) (by decide) (by decide),hlt 2 3 (by decide) (by decide) (by decide)⟩
  rw [hEq,hm0]
  rfl

theorem identity_action (x : Weight) :
    signedPerm identityTerm.1 identityTerm.2 x=x := by
  apply V4.ext4 <;> simp [identityTerm,signedPerm,V4.get]

theorem identity_sign : weylSign identityTerm.1 identityTerm.2=1 := by decide +kernel

theorem identity_count :
    (weylTerms.map fun w => if w=identityTerm then (1:ℤ) else 0).sum = 1 := by decide +kernel

/-- Coefficient of e^z in the Weyl alternant A_(x+rho). -/
def alternantCoeff (x z : Weight) : ℤ :=
  (weylTerms.map fun w =>
    if signedPerm w.1 w.2 (x+rho)=z then weylSign w.1 w.2 else 0).sum

theorem alternant_dominant (x y : Weight) (hx : dominant x) (hy : dominant y) :
    alternantCoeff x (y+rho)=if x=y then 1 else 0 := by
  have h (w : List ℕ×ℕ) (hw : w∈weylTerms) :
      (if signedPerm w.1 w.2 (x+rho)=y+rho then weylSign w.1 w.2 else 0) =
        if x=y then (if w=identityTerm then 1 else 0) else 0 := by
    by_cases e : signedPerm w.1 w.2 (x+rho)=y+rho
    · have hc : chamber (signedPerm w.1 w.2 (x+rho)) := e ▸ shifted_chamber y hy
      have hw' := only_dominant w hw (x+rho) (shifted_chamber x hx) hc
      rw [hw',identity_action] at e
      have hxy : x=y := by
        apply V4.ext4
        · have he := congrArg V4.a e; simp only [V4.add_a] at he; omega
        · have he := congrArg V4.b e; simp only [V4.add_b] at he; omega
        · have he := congrArg V4.c e; simp only [V4.add_c] at he; omega
        · have he := congrArg V4.d e; simp only [V4.add_d] at he; omega
      subst w
      subst y
      simp [identity_action,identity_sign]
    · by_cases he : x=y
      · subst y
        have hw' : w≠identityTerm := by rintro rfl; exact e (identity_action _)
        simp [e,hw']
      · simp [e,he]
  unfold alternantCoeff
  rw [List.map_congr_left h]
  split
  · exact identity_count
  · simp

#print axioms alternant_dominant
end KTSymplectic
