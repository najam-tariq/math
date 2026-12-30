module
public import Bridge.Descent
import all Bridge.Descent
public section
namespace HS.Classified.Descent

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {S : Type} [Group S] {A B Z : Subgroup S}

@[expose] def stable (T : S →* S) (B : Subgroup S) := ∀ x ∈ B, T x ∈ B
@[expose] def abelian (B : Subgroup S) := ∀ x ∈ B, ∀ y ∈ B, Commute x y
@[expose] def central (B Z : Subgroup S) := ∀ x ∈ B, ∀ y ∈ Z, Commute x y

@[expose] def moves (A B Z : Subgroup S) : Prop :=
  ∀ x ∈ A, x ≠ 1 → ∀ z ∈ Z, ∃ b ∈ B, b*x*b⁻¹ = x*z

theorem compose {x g h y z : S} (hg : g*x*g⁻¹ = x*y)
    (hh : h*x*h⁻¹ = x*z) (hc : Commute g z) :
    (g*h)*x*(g*h)⁻¹ = x*(y*z) := by
  calc
    _ = g*(h*x*h⁻¹)*g⁻¹ := by group
    _ = (g*x*g⁻¹)*(g*z*g⁻¹) := by rw [hh]; group
    _ = _ := by rw [hg,hc.eq,mul_inv_cancel_right,mul_assoc]

theorem transfer_moves {T : S →* S} (hB : stable T B) (hZ : stable T Z)
    (hcomm : central B Z) {x b z : S} (hx : T x = x) (hb : b ∈ B) (hz : z ∈ Z)
    (he : b*x*b⁻¹ = x*z) (l : ℕ) :
    transfer T l b * x * (transfer T l b)⁻¹ = x * transfer T l z := by
  have ht {u v : S} (h : u*x*u⁻¹ = x*v) : T u*x*(T u)⁻¹ = x*T v := by
    rw [← hx,← map_inv,← map_mul,← map_mul,← map_mul,h]
  have h2 := compose he (ht he) (hcomm _ hb _ (hZ _ hz))
  unfold transfer
  split
  · exact h2
  · exact compose h2 (ht (ht he)) (hcomm _ (B.mul_mem hb (hB _ hb)) _ (hZ _ (hZ _ hz)))

variable (T : S →* S) (Z : Subgroup S)

@[expose] def restrictT (h : stable T Z) : Z →* Z :=
  (T.comp Z.subtype).codRestrict Z (fun x => h _ x.property)

theorem restricted_card [Finite S] (h : stable T Z) :
    Nat.card (fix (restrictT T Z h)) = Nat.card (Z ⊓ fix T : Subgroup S) := by
  rw [← Subgroup.card_map_of_injective (K:=fix (restrictT T Z h)) Z.subtype_injective]
  apply congrArg (fun D : Subgroup S => Nat.card D)
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,(fix_iff _ _).mpr
      (congrArg Subtype.val ((fix_iff _ _).mp hy))⟩
  · rintro ⟨hx,hf⟩
    exact ⟨⟨x,hx⟩,(fix_iff _ _).mpr (Subtype.ext ((fix_iff T x).mp hf)),rfl⟩

#print axioms restricted_card
#print axioms transfer_moves

theorem transfer_survives [Finite S] (st : stable T Z) (ha : abelian Z)
    {p q l : ℕ} (hp : p.Prime) (hZ : ∀ x ∈ Z, x^p = 1)
    (hl : l=2 ∨ l=3) (hq : 1 < q)
    (hcard : Nat.card Z = q^l) (hfix : Nat.card (Z ⊓ fix T : Subgroup S) = q) :
    ∃ z ∈ Z, transfer T l z ≠ 1 := by
  have he : ∀ z : Z, z^p = 1 := fun z => Subtype.ext (hZ _ z.property)
  have hf := (restricted_card T Z st).trans hfix
  rcases hl with rfl | rfl
  · obtain ⟨x,hx⟩ := norm_two _ hp he hq hcard hf
    exact ⟨x,x.property,fun h => hx (Subtype.ext h)⟩
  · obtain ⟨x,hx⟩ := norm_three _ hp he
      (fun x y => Subtype.ext (ha _ x.property _ y.property).eq) hq hcard hf
    exact ⟨x,x.property,fun h => hx (Subtype.ext h)⟩

variable {T Z}

theorem fixed_bound {H : Subgroup S} [Finite S]
    {l : ℕ} (hl : l=2 ∨ l=3) (hT : ∀ x, T^[l] x = x)
    (aH : A ≤ H) (bH : B ⊓ fix T ≤ H) (zH : Z ⊓ fix T ≤ H)
    (sb : stable T B) (sz : stable T Z) (ab : abelian B) (az : abelian Z)
    (bc : central B Z) (ac : central A Z)
    (hA : ∀ x ∈ A, T x = x)
    {W : Subgroup S} (wz : W ≤ Z) (hm : moves A B W)
    (hn : ∃ z ∈ W, transfer T l z ≠ 1)
    (X : Type) [Finite X] [MulAction H X] [FaithfulSMul H X] :
    Nat.card A ≤ Nat.card X := by
  let v : W →* H := {
    toFun := fun z => ⟨transfer T l z.val,zH (transfer_fixed T hl hT sz az (wz z.property))⟩
    map_one' := Subtype.ext (by change transfer T l 1 = 1; simp [transfer])
    map_mul' := fun x y => Subtype.ext (transfer_mul T l sz az (wz x.property) (wz y.property)) }
  let u := Subgroup.inclusion aH
  have mix : ∀ x z, Commute (u x) (v z) := fun x z =>
    Subtype.ext (ac _ x.property _ (transfer_fixed T hl hT sz az (wz z.property)).1).eq
  have shift : ∀ x, x ≠ 1 → ∀ z, IsConj (u x) (u x * v z) := by
    intro x hx z
    obtain ⟨b,hb,hb'⟩ := hm _ x.property (fun e => hx (Subtype.ext e)) _ z.property
    refine isConj_iff.mpr ⟨⟨transfer T l b,bH (transfer_fixed T hl hT sb ab hb)⟩,?_⟩
    exact Subtype.ext (transfer_moves sb sz bc (hA _ x.property) hb (wz z.property) hb' l)
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite W
  obtain ⟨z,hz,hne⟩ := hn
  exact OrbitDifference.plain X ⟨u,v,mix,shift⟩ ⟨⟨z,hz⟩,fun he => hne (congrArg Subtype.val he)⟩

#print axioms transfer_survives
#print axioms fixed_bound

end HS.Classified.Descent
