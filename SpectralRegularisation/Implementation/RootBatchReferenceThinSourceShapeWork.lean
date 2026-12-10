module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceFactorEndWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinDataAfterRecordWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinAllLocationsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootIndividualReference

theorem source_width_after_group_gather {n r l F G u : ℕ} {D : SourceData n r l}
    (left : Bool) (levels : Fin n→ℕ) (g : Fin (groupCount (orderedLevel levels)))
    (s panel a : MachineState) (pc : s.pc=0) (dim : s.indices 178100=n) (idx : s.indices 181220=g.val)
    (rec : StoredRun (orderedLevel levels) (s.indices 180013) g s.memory)
    (view : SourceView n levels D.X₀ D.W₀ D.eigenvals F s) (inputs : NumeratorInputs D G s) (room : G≤s.indices 31)
    (run : execute (occupiedNumeratorProgram left) u s=some panel) (halt : Halted (occupiedNumeratorProgram left) panel)
    (prep : execute (rawNumeratorPackingArgs left) (9*(2^groupLevel (orderedLevel levels) g)+55) {panel with pc:=0}=some a) :
    a.indices 0=groupSize (orderedLevel levels) g ∧ a.indices 1=numeratorWidth left r l := by
  obtain ⟨v,k,ex,h,_,_,_,_,_,count,bit,_,ops,_⟩:=occupied_numerator_block left levels g s pc dim idx rec view inputs room
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ run ex halt h).2
  subst k
  let c:MachineState:={panel with pc:=0}
  obtain ⟨out,go,_,size,w,_⟩:=raw_numerator_packing_args left c rfl _ bit
  have e : a=out:=Option.some.inj (prep.symm.trans go)
  subst out
  exact ⟨size.trans count,w.trans (numerator_width ops left)⟩

theorem written_locations (left : Bool) {floor t : ℕ} {s out : MachineState} (bounds : NLARootBatch.Packed.ThinLocations floor s)
    (run : execute (writeGroupThinRecord left) t s=some out) : NLARootBatch.Packed.ThinLocations floor out := by
  have k:=written_factor_ports left run
  refine ⟨?_,?_,?_,?_⟩
  · rw [k 132854 (by decide)];exact bounds.u
  · rw [k 132780 (by decide)];exact bounds.h
  · intro p;rw [k _ (by cases p <;> decide)];exact bounds.col p
  · intro p;rw [k _ (by cases p <;> decide)];exact bounds.bias p
end NLARootBatch.ReferenceTransport
end
