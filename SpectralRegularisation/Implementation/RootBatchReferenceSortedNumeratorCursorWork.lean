module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorRowsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorLoopWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceDataRowWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups
  NLARootIndividualReference NLARootBatch.ReferencePrecision NLABalancedRecoveryStageSequence
def numeratorCycleBody (left : Bool) := sequenceProgram (sortedNumeratorRow left) writeNumeratorPole
def collectNumeratorRows (left : Bool) := numeratorRowLoop (numeratorCycleBody left)

structure NumeratorCursor {n r l : ℕ} (left : Bool) (D : SourceData n r l) (levels : Fin n→ℕ)
    (F G start count matrix poles u : ℕ) (origin : ℕ→ℝ) (s : MachineState) : Prop where
  pc : s.pc=0
  dim : s.indices 178100=n
  rank : s.indices 178101=start+u
  stop : s.indices 133021=start+count
  first : s.indices 181230=matrix
  pole_base : s.indices 181231=poles
  cursor : s.indices 181214=matrix+2*(u*numeratorWidth left r l)
  pole_cursor : s.indices 181233=poles+2*u
  stride : s.indices 181234=2*numeratorWidth left r l
  one : s.indices 181235=1
  two : s.indices 181236=2
  top : s.indices 31=poles+2*count
  view : SourceView n levels D.X₀ D.W₀ D.eigenvals F s
  operands : NumeratorInputs D G s
  rows : NumeratorRows left D levels start u matrix poles s.memory
  prefix_memory : ∀ x, x<matrix → s.memory x=origin x

def rowPrice {n r l : ℕ} (D : SourceData n r l) (left : Bool) (levels : Fin n→ℕ) (i : Fin n) : ℕ :=
  let orig:=sortedPermutation levels i
  let b:=2^orderedLevel levels i
  23*numeratorWidth left r l+106+3*NLARootRealDyadicCount.ceiling (rowLength D.W₀ orig)+
    11*(Nat.clog 2 (orig.val+1)+Nat.clog 2 (b+1))
end NLARootBatch.ReferenceTransport
end
