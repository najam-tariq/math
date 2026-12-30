module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
import CFSG.Certified.Classification

public section

/-- The pinned unconditional classification theorem applied to the universe of
the almost simple statement. Nothing about exact covers is an input. -/
theorem HS.Classified.classification : TauCeti.ClassificationStatement.{0} :=
  TauCeti.classificationStatement_iff.mpr CFSG.Certified.classification_finite_simple_groups

#print axioms HS.Classified.classification
