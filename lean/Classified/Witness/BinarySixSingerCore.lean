module

public import Witness.BinarySixSingerShape
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

open Matrix
open scoped MatrixGroups

set_option maxRecDepth 8192
namespace HS.AlmostSimple.BinarySixSinger

open BinarySinger

def coreMap (g : BinarySL 6) (hg : orderOf g=31) : Module.End K (core g) :=
  ((L g).comp (core g).subtype).codRestrict (core g)
    (fun x => average_ker_invariant _ (pow_from_order g hg) x.property)

theorem core_map_val (g : BinarySL 6) (hg : orderOf g=31) (x : core g) :
    (coreMap g hg x).val=L g x.val := rfl

theorem core_pow_val (g : BinarySL 6) (hg : orderOf g=31) (n : ℕ) (x : core g) :
    (((coreMap g hg)^n) x).val=((L g)^n) x.val := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ',Module.End.mul_apply,core_map_val,ih]

local instance : Finite Point := inferInstanceAs (Finite {v : V // v≠0})

private def pointsIn (W : Submodule K V) : Set Point := {p | p.val ∈ W}

private def pointsCoreEquiv (W : Submodule K V) :
    (pointsIn W) ≃ {v : W // v≠0} where
  toFun p := ⟨⟨p.val.val,p.property⟩,fun h => p.val.property (congrArg (fun x : W => x.val) h)⟩
  invFun w := ⟨⟨w.val.val,fun h => w.property (Subtype.ext h)⟩,w.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem pointsCoreCard (g : BinarySL 6) (hg : orderOf g=31) :
    (pointsIn (core g)).ncard = 31 := by
  rw [← Nat.card_coe_set_eq,Nat.card_congr (pointsCoreEquiv (core g)),nonzero_card,core_finrank g hg]
  decide

private theorem orbit_card (g : BinarySL 6) (hg : orderOf g=31)
    (p : Point) (hp : g • p≠p) : (MulAction.orbit (P g) p).ncard=31 := by
  let s := MulAction.stabilizer (P g) p
  let U := MulAction.orbit (P g) p
  have h := s.card_mul_index
  change Nat.card s * (MulAction.stabilizer (P g) p).index = Nat.card (P g) at h
  rw [MulAction.index_stabilizer,cardP g hg] at h
  have hd : U.ncard ∣ 31 := ⟨Nat.card s,h.symm.trans (Nat.mul_comm _ _)⟩
  have hn : U.ncard≠1 := by
    intro he
    have hs : Subsingleton U := (Nat.card_eq_one_iff_unique.mp (by rwa [Nat.card_coe_set_eq])).1
    let x : U := ⟨p,1,one_smul _ _⟩
    let y : U := ⟨g • p,⟨g,Subgroup.mem_zpowers g⟩,rfl⟩
    exact hp (congrArg Subtype.val (hs.elim y x))
  exact ((Nat.dvd_prime (by decide : Nat.Prime 31)).mp hd).resolve_left hn

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Every nonzero vector of the invariant five-dimensional complement
lies in a single cyclic orbit. -/
theorem core_power_orbit (g : BinarySL 6) (hg : orderOf g=31)
    (x y : core g) (hx : x≠0) (hy : y≠0) :
    ∃ n : ℕ, ((coreMap g hg)^n) x=y := by
  let p : Point := ⟨x.val,fun h => hx (Subtype.ext h)⟩
  let q : Point := ⟨y.val,fun h => hy (Subtype.ext h)⟩
  have hmoved : g • p≠p := by
    intro he
    have hh : L g x.val=x.val := congrArg (fun z : Point => z.val) he
    exact hx (Subtype.ext (fixed_vector_uniqueness_in_ker (L g) hh x.property))
  have hsub : MulAction.orbit (P g) p ⊆ pointsIn (core g) := by
    intro z hz
    obtain ⟨a,ha⟩ := hz
    obtain ⟨k,hk⟩ := mem_powers_iff_mem_zpowers.mpr a.property
    change g^k = a.val at hk
    have he : L a.val x.val=z.val := congrArg (fun w : Point => w.val) ha
    rw [← hk,map_pow] at he
    change z.val ∈ core g
    rw [← he,← core_pow_val g hg k x]
    exact (((coreMap g hg)^k) x).property
  have he : MulAction.orbit (P g) p=pointsIn (core g) :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [pointsCoreCard g hg,orbit_card _ hg _ hmoved])
  have hqCore : q ∈ pointsIn (core g) := y.property
  have hq : q ∈ MulAction.orbit (P g) p := (congrArg (fun S : Set Point => q∈S) he).mpr hqCore
  obtain ⟨a,ha⟩ := hq
  obtain ⟨k,hk⟩ := mem_powers_iff_mem_zpowers.mpr a.property
  change g^k=a.val at hk
  have hxy : L a.val x.val=y.val := congrArg (fun w : Point => w.val) ha
  rw [← hk,map_pow] at hxy
  exact ⟨k,Subtype.ext ((core_pow_val g hg k x).trans hxy)⟩

#print axioms core_power_orbit
end HS.AlmostSimple.BinarySixSinger
