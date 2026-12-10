module

public import SpectralRegularisation.Implementation.SeedTriangularJitterCopyShiftWork
public import SpectralRegularisation.Implementation.SeedEigenvectorDirectMeaningWork

@[expose] public section

/-! Actual strided gathering of the shifted diagonal into its output buffer.
The preceding shifted-matrix contract is proved by copy_shift_execution. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularJitterGather
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAMatrixMemoryRefinement
  NLASeedTriangularJitterAllocatedProgram NLASeedTriangularJitterAllocatedState
  NLASeedTriangularJitterCopyShift NLAComplexSelectionMemory NLARootSeedDiagonalShift

structure GatheredResult (initial current : MachineState) : Prop where
  cache : Cache initial current
  matrix : readMatrix current.memory (initial.indices 31) (initial.indices 0)=
    shiftedTriangular (readMatrix initial.memory (initial.indices 91065) (initial.indices 0))
      (initial.registers 90000/(8*(initial.indices 0:ℝ)))
  nodes : ∀ j : Fin (initial.indices 0),
    word current.memory (initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0) j.val=
      shiftedTriangular (readMatrix initial.memory (initial.indices 91065) (initial.indices 0))
        (initial.registers 90000/(8*(initial.indices 0:ℝ))) j j
  step : current.registers 190=initial.registers 90000/(8*(initial.indices 0:ℝ))
  memory : ∀ x,x < initial.indices 31 ∨
    initial.indices 31+2*(initial.indices 0*initial.indices 0)+4*initial.indices 0 ≤ x →
    current.memory x=initial.memory x
  indices : ∀ i,90000 ≤ i → i < 100000 ∨ 102000 ≤ i → current.indices i=initial.indices i
  reals : ∀ i,193 ≤ i → current.registers i=initial.registers i

theorem gather_execution (initial shifted : MachineState) (hp : shifted.pc=address 5)
    (h : ShiftedResult initial shifted) :
    ∃ ticks current,execute triangularJitterProgram ticks shifted=some current ∧ current.pc=address 7 ∧
      ticks ≤ 11*initial.indices 0+14 ∧ GatheredResult initial current := by
  let readyRaw:=run gatherAssignments {shifted with pc:=0}
  let ready:=callResult 5 6 readyRaw
  have hsRaw:=program_correct gatherAssignments {shifted with pc:=0} rfl
  have heSetup : execute triangularJitterProgram 5 shifted=some ready :=
    execute_call 5 6 (program gatherAssignments) (by decide) rfl shifted readyRaw hp 4 hsRaw.1 hsRaw.2.1
  have hrABI:=gather_abi h.cache
  have hrN : ready.indices 0=initial.indices 0 := hrABI.1
  have hrSource : ready.indices 16=initial.indices 31 := hrABI.2.1
  have hrOutput : ready.indices 17=initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0 := hrABI.2.2.1
  have hrStride : ready.indices 20=initial.indices 0+1 := hrABI.2.2.2
  have hrCache : Cache initial ready :=
    h.cache.transfer (fun i hi=>gather_index_frame _ i (by have :=hi.1;omega)
      (by have :=hi.1;omega) (by have :=hi.1;omega) (by have :=hi.1;omega))
  have hrMemory : ready.memory=shifted.memory := run_memory gatherAssignments {shifted with pc:=0}
  have hrReals : ready.registers=shifted.registers := run_reals gatherAssignments {shifted with pc:=0}
  obtain ⟨gatherTicks,gatheredRaw,heRaw,hh,hpc,hWords,hMemory,hN,hIndices,hReals,hClock⟩:=
    NLAToomStridedGather.gatherProgram_correct (initial.indices 0) (initial.indices 31)
      (initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0)
      (initial.indices 0+1) {ready with pc:=0} rfl hrN hrSource hrOutput hrStride (by omega)
      (Or.inr (by nlinarith))
  let current:=callResult 6 7 gatheredRaw
  have heGather : execute triangularJitterProgram (gatherTicks+1) ready=some current :=
    execute_call 6 7 NLAToomStridedGather.gatherProgram (by decide) rfl ready gatheredRaw rfl _ heRaw hh
  have heAll:=NLAScalarTrialSelector.execute_trans triangularJitterProgram 5 (gatherTicks+1)
    shifted ready current heSetup heGather
  have hReadyMatrix : readMatrix ready.memory (initial.indices 31) (initial.indices 0)=
      shiftedTriangular (readMatrix initial.memory (initial.indices 91065) (initial.indices 0))
        (initial.registers 90000/(8*(initial.indices 0:ℝ))) := by
    rw [hrMemory]
    exact h.matrix
  refine ⟨5+(gatherTicks+1),current,heAll,rfl,by omega,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact hrCache.transfer (fun i hi=>hIndices i (by have :=hi.1;omega))
  · have hpref:=NLASeedEigenvectorDirectMeaning.matrix_prefix (initial.indices 0) (initial.indices 31)
        (initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0)
        ready.memory current.memory (by omega) (fun x hx=>hMemory x (Or.inl hx))
    exact hpref.trans hReadyMatrix
  · intro j
    have hw:=hWords j.val j.is_lt
    change word current.memory (initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0) j.val=
      word ready.memory (initial.indices 31) ((initial.indices 0+1)*j.val) at hw
    rw [show (initial.indices 0+1)*j.val=initial.indices 0*j.val+j.val by ring] at hw
    change word current.memory _ j.val=readMatrix ready.memory (initial.indices 31) (initial.indices 0) j j at hw
    rw [hReadyMatrix] at hw
    exact hw
  · exact (hReals 190 (by omega)).trans ((congrFun hrReals 190).trans h.step)
  · intro x hx
    have hg : x < initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0 ∨
        initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0+2*initial.indices 0 ≤ x := by
      rcases hx with hx|hx <;> omega
    have hs : x < initial.indices 31 ∨ initial.indices 31+2*(initial.indices 0*initial.indices 0) ≤ x := by
      rcases hx with hx|hx <;> omega
    exact (hMemory x hg).trans ((congrFun hrMemory x).trans (h.memory x hs))
  · intro i hi hj
    exact (hIndices i (by omega)).trans ((gather_index_frame _ i (by omega) (by omega) (by omega) (by omega)).trans (h.indices i hi hj))
  · intro i hi
    exact (hReals i (by omega)).trans ((congrFun hrReals i).trans (h.reals i hi))

end NLASeedTriangularJitterGather
end
