module

public import SpectralRegularisation.Implementation.RootBatchReferenceResidueCoefficientWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFetchedPlanesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFetchedOriginalRowsWork
public import SpectralRegularisation.Implementation.RootBatchDirectoryContributionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.TriangularPreparation NLANodewiseQuotient

def genuineSelectedGroup (b rows q d : ℕ) (U : ℕ→ℕ→ℂ) (tri : Bool→ℕ→ℕ→ℝ) (z : ℂ) (poles : ℕ→ℂ) : SelectedGroup :=
  ⟨b,rows,q,d,fun part i j=>complexPlane part (U i j),tri,z,poles⟩

theorem fetched_selected_group_inputs {n r l start rows b d address floor cap matrix poles q : ℕ} {left : Bool}
    {D : SourceData n r l} {levels : Fin n→ℕ} {U : ℕ→ℕ→ℂ} {src image f : MachineState} {rc rb : Bool→ℕ} {tri : Bool→ℕ→ℕ→ℝ}
    (origin : OriginalFactorSource left D levels start rows src)
    (cf : FactoredNumerator left D levels start rows matrix poles b q U src image)
    (rowCount : src.indices 0=rows) (sourceWidth : src.indices 1=numeratorWidth left r l)
    (rt : StoredRDescriptor floor cap address n b d rows rc rb tri image.memory)
    (fields : LoadedReferenceFields rows b d q image f rc rb) (inside : start+rows≤n)
    (mem : f.memory=image.memory) (topI : image.indices 31≤f.indices 31) (topR : cap≤f.indices 31)
    (width : f.indices 143000=numeratorWidth left r l) (z : ℂ)
    (node : complexWord f.memory (f.indices 132750)=z) (nodeLive : f.indices 132750+2≤f.indices 31)
    (compact : compactRowBase f left+2*f.indices 143000≤f.indices 31)
    (sum : f.indices 132797+2*d≤f.indices 31)
    (nz : ∀ i,i<rows → z≠groupPole left D levels start i)
    (near : ∀ i,i<rows → ‖z-groupPole left D levels start i‖≤4)
    (spacing : ∀ i,i<rows → ∀ j,j<rows → i≠j → (groupScale b)⁻¹≤‖groupPole left D levels start i-groupPole left D levels start j‖)
    (ratio : ∀ i,i<rows → ‖originalTerm f left i/(z-groupPole left D levels start i)‖≤2*groupScale b) :
    (genuineSelectedGroup b rows q d U tri z (groupPole left D levels start)).Inputs f n left := by
  obtain ⟨u,r⟩:=fields.packed_sources cf rt mem topI topR
  obtain ⟨sources,hSpan,rank⟩:=fields.original_rows cf inside mem topI width z node nodeLive
  have transformed:=residue_controls_transformed origin cf rowCount sourceWidth inside (by have:=rt.positive;omega)
    mem width fields z (groupPole left D levels start) nz near ratio
  exact ⟨u,r,sources,rank,hSpan,compact,fields.scale,nz,spacing,sum,transformed,ratio⟩
end NLARootBatch.ReferenceTransport
end
