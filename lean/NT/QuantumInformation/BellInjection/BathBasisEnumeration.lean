import NT.QuantumInformation.BellInjection.PhysicalHamiltonian

open scoped Classical
namespace FastScramblers

/-- Enumerate the bath-function basis using the same decision procedure
as the generic physical identities. This keeps specialization to actual
site labels from choosing a different finite enumeration. -/
@[implicit_reducible] noncomputable instance (priority := high) canonicalBathBasisFintype
    {J : Type*} [Fintype J] (m : ℕ) : Fintype (BathBasis J m) :=
  @Pi.instFintype J (fun _ => BathSite m) (Classical.decEq J) inferInstance (fun _ => inferInstance)

theorem canonicalBathBasis_card {J : Type*} [Fintype J] (m : ℕ) :
    Fintype.card (BathBasis J m) = (2*m)^Fintype.card J := by
  have h := @Fintype.card_fun J (BathSite m) (Classical.decEq J) _ _
  exact h.trans (congrArg (fun k => k^Fintype.card J) (bathSite_card m))

end FastScramblers
