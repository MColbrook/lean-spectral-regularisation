module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsPreparationWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsSignWork

@[expose] public section

/-! Actual first-nine-stage prefix from original ordinary X/Y/weight words.
Prepared arrays and the sign execution witness are constructed internally. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAMatrixMemoryRefinement
  NLAMemoryBaseCompiler NLAIndividualPhysicalSigns
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState
open scoped BigOperators Matrix.Norms.L2Operator

def inputX (initial : MachineState) : CMatrix (initial.indices 0) :=
  readMatrix initial.memory (initial.indices 110001) (initial.indices 0)
def inputY (initial : MachineState) : CMatrix (initial.indices 0) :=
  readMatrix initial.memory (initial.indices 110002) (initial.indices 0)
def inputWeights (initial : MachineState) : Fin (initial.indices 0) → ℝ :=
  fun i=>initial.memory (initial.indices 110003+i.val)
def signPrefixSources : List Program := NLAIndividualAllocatedDirectionsProgram.sources.take 9

theorem matrix_ray (n base cut : ℕ) (before after : ℕ→ℝ)
    (hCut : cut ≤ base) (hMemory : ∀ a,cut ≤ a → after a=before a) :
    readMatrix after base n=readMatrix before base n := by
  ext i j
  apply Complex.ext
  · exact hMemory _ (by omega)
  · exact hMemory _ (by omega)

theorem sign_prefix (initial : MachineState) (hn : 1 ≤ initial.indices 0)
    (hX : initial.indices 110001+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 110002+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hW : initial.indices 110003+initial.indices 0 ≤ initial.indices 31)
    (hYX : inputY initial*inputX initial=1) (hWeights : ∀ i,0 ≤ inputWeights initial i) :
    ∃ (ticks : ℕ) (final : MachineState) (k : ℕ) (logicalFinal : MachineState),
      ChainExecution signPrefixSources initial ticks final ∧
      ticks ≤ 4000*(initial.indices 0+1)^2 ∧ Persistent initial final ∧
      StateRel 110900 110901 (initial.indices 31) logicalFinal final ∧
      ComputedSignDirections true (inputWeights initial)
        (fun j i=>inputY initial i j) (fun j i=>inputX initial j i) logicalFinal.memory k ∧
      (2^k)^2 < 4*initial.indices 0 ∧
      ‖storedOutputDirection (initial.indices 0) logicalFinal.memory
        (scaledOutputBase (initial.indices 0) (initial.indices 0))‖ ≤ 1/2 ∧
      ‖storedOutputDirection (initial.indices 0) logicalFinal.memory
        (scaledOutputBase (initial.indices 0) (initial.indices 0)+initial.indices 0)‖ ≤ 1/2 ∧
      readMatrix final.memory (initial.indices 31+virtualRight (initial.indices 0)) (initial.indices 0)=
        (inputX initial).transpose := by
  obtain ⟨tp,prepared,hPreparedTrace,hPreparedClock,hPrepared,hYArray,hXArray,hInput⟩:=
    prepare_inputs initial hn hX hY hW
  have hInput' : ConventionalSignInputs false (inputWeights initial)
      (fun i j=>inputY initial i j) (fun i j=>inputX initial j i)
      (virtualLeft (initial.indices 0)) (virtualRight (initial.indices 0)) (virtualWeights (initial.indices 0))
      (logicalView (initial.indices 31) prepared) := hInput
  obtain ⟨k,ts,logicalFinal,final,hSignTrace,hSignClock,hFinal,hRel,hComputed,hScale,hLeft,hRight,hRay⟩:=
    sign_stage hPrepared hn (inputX initial) (inputY initial) hYX (inputWeights initial) hWeights hInput'
  have hJoined:=NLARootSeedTriangularJoin.chain_append hPreparedTrace _ final _ hSignTrace
  have hCut : initial.indices 31+scaledOutputBase (initial.indices 0) (initial.indices 0)+2*initial.indices 0 ≤
      initial.indices 31+virtualRight (initial.indices 0) := by
    have hc:=(arena_layout (initial.indices 0)).1
    unfold virtualRight
    omega
  have hXT : readMatrix final.memory (initial.indices 31+virtualRight (initial.indices 0)) (initial.indices 0)=
      (inputX initial).transpose :=
    (matrix_ray _ _ _ _ _ hCut hRay).trans hXArray
  refine ⟨tp+(2*ts+1),final,k,logicalFinal,?_,?_,hFinal,hRel,hComputed,hScale,hLeft,hRight,hXT⟩
  · simpa only [signPrefixSources,preparationSources,NLAIndividualAllocatedDirectionsProgram.sources,List.take,
      List.cons_append,List.nil_append,List.append_assoc] using hJoined
  · nlinarith only [hPreparedClock,hSignClock,Nat.zero_le (initial.indices 0),
      Nat.zero_le (initial.indices 0*initial.indices 0)]

end NLAIndividualAllocatedDirectionsExecution
end
