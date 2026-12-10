module

public import SpectralRegularisation.Implementation.RootBatchReferenceThinSourceShapeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootIndividualReference

def OriginalFactorSource {n r l : ℕ} (left : Bool) (D : SourceData n r l) (levels : Fin n→ℕ) (start rows : ℕ)
    (source : MachineState) : Prop :=
  ∀ u,u<rows → ∀ i : Fin n,i.val=start+u → ∀ j,j<numeratorWidth left r l →
     NLAPolynomialDegree.readComplex source.memory (source.indices 15) (u*numeratorWidth left r l+j)=
     scaledNumeratorEntry left D (sortedPermutation levels i) j

theorem original_factor_source_after_gather {n r l F G u : ℕ} {D : SourceData n r l}
    (left : Bool) (levels : Fin n→ℕ) (g : Fin (groupCount (orderedLevel levels)))
    (s panel a : MachineState) (pc : s.pc=0) (dim : s.indices 178100=n) (idx : s.indices 181220=g.val)
    (rec : StoredRun (orderedLevel levels) (s.indices 180013) g s.memory)
    (view : SourceView n levels D.X₀ D.W₀ D.eigenvals F s) (inputs : NumeratorInputs D G s) (room : G≤s.indices 31)
    (run : execute (occupiedNumeratorProgram left) u s=some panel) (halt : Halted (occupiedNumeratorProgram left) panel)
    (prep : execute (rawNumeratorPackingArgs left) (9*(2^groupLevel (orderedLevel levels) g)+55) {panel with pc:=0}=some a) :
    OriginalFactorSource left D levels (runStart (orderedLevel levels) g) (groupSize (orderedLevel levels) g) a := by
  obtain ⟨v,k,ex,h,rows,_,mat,_,_,_,bit,_,_,_⟩:=occupied_numerator_block left levels g s pc dim idx rec view inputs room
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ run ex halt h).2
  subst k
  let c:MachineState:={panel with pc:=0}
  obtain ⟨out,go,_,_,_,src,_,_,_,_,_,_,mem⟩:=raw_numerator_packing_args left c rfl _ bit
  have e : a=out:=Option.some.inj (prep.symm.trans go);subst out
  intro k hk i index j hj
  rw [src];change NLAPolynomialDegree.readComplex a.memory (panel.indices 181230) _=_
  rw [mat,mem];exact rows.words k hk i index j hj
end NLARootBatch.ReferenceTransport
end
