module

public import SpectralRegularisation.Implementation.RootBatchReferenceActualCofactorBoundWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed

/-- Given the target's actual residue-coordinate bound, the separate Hc
condition required by SelectedGroup.Inputs follows for the same compact row. -/
theorem residue_controls_transformed {n r l start rows b d matrix poles q : ℕ} {left : Bool}
    {D : SourceData n r l} {levels : Fin n→ℕ} {U : ℕ→ℕ→ℂ} {src image f : MachineState} {rc rb : Bool→ℕ}
    (origin : OriginalFactorSource left D levels start rows src)
    (cf : FactoredNumerator left D levels start rows matrix poles b q U src image)
    (rowCount : src.indices 0=rows) (sourceWidth : src.indices 1=numeratorWidth left r l)
    (inside : start+rows≤n) (n1 : 1≤n) (mem : f.memory=image.memory)
    (width : f.indices 143000=numeratorWidth left r l) (fields : LoadedReferenceFields rows b d q image f rc rb)
    (z : ℂ) (eigen : ℕ→ℂ) (nz : ∀ i,i<rows → z≠eigen i)
    (near : ∀ i,i<rows → ‖z-eigen i‖≤4)
    (ratio : ∀ i,i<rows → ‖originalTerm f left i/(z-eigen i)‖≤2*groupScale b) :
    ∀ k,k<q → ‖transformedCoeff f left k‖≤16*(n:ℝ)*groupScale b := by
  apply original_cofactor_coefficient origin cf rowCount sourceWidth inside n1 mem width fields z eigen
    (fun i=>originalTerm f left i/(z-eigen i)) _ near ratio
  intro i hi;have h:=sub_ne_zero.mpr (nz i hi);field_simp
end NLARootBatch.ReferenceTransport
end
