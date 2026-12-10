module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryScalarEntryGatherWork; original source SHA256
66fdeb83956362453e75bba51ab9d4e278f713164646accc8d856412289b6530. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryScalarEntryScatterStageWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryScalarEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree NLAFFTClientReferenceCauchyQueryLayout

structure GatherOutput (radix n k r row column lambda left right B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (scalarEntryProgram radix) ticks initial=some final
  pc : final.pc=address radix 11
  geometry : Geometry n k r row column lambda left right B final
  words : ∀ j,j<samples r → readComplex final.memory (scratch n k r B) j=
    readComplex initial.memory B (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)
  memory : ∀ x,x<scratch n k r B ∨ scratch n k r B+2*samples r≤x → final.memory x=initial.memory x
  indices : ∀ i,43700 ≤ i → final.indices i=initial.indices i
  frontier : final.indices 17=initial.indices 17
  denominator : final.indices 42319=initial.indices 42319
  reals : ∀ i,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤28*samples r+33

theorem gather_correct (radix n k r row column lambda left right B : ℕ)
    (initial : MachineState) (hp : initial.pc=address radix 9)
    (h : Geometry n k r row column lambda left right B initial)
    (hRow : row<k) (hColumn : column<k) :
    ∃ ticks final,GatherOutput radix n k r row column lambda left right B ticks initial final := by
  let u:=prepared radix 9 10 gatherAssignments initial
  have hSetup : execute (scalarEntryProgram radix) 7 initial=some u :=
    setup_execution radix 9 10 gatherAssignments (by decide) rfl initial hp
  have hUMemory : u.memory=initial.memory:=prepared_memory radix 9 10 gatherAssignments initial
  have hUReals : u.registers=initial.registers:=prepared_reals radix 9 10 gatherAssignments initial
  have hG : Geometry n k r row column lambda left right B u:=geometry_prepared radix 9 10
    n k r row column lambda left right B initial h gatherAssignments (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hArgs : let t:=run gatherAssignments {initial with pc:=0}
      t.indices 0=samples r ∧ t.indices 1=1 ∧ t.indices 2=k*k ∧ t.indices 3=1 ∧
      t.indices 15=B+2*(row*k+column) ∧ t.indices 16=scratch n k r B := by
    simp [gatherAssignments,run,applyAssignment,destination,value,h.samplesArg,h.squareArg,h.targetArg,
      h.scratchArg,h.zero]
  obtain ⟨hR,hC,hSS,hDS,hS,hO⟩:=hArgs
  have uR : u.indices 0=samples r := by rw [prepared_index];exact hR
  have uC : u.indices 1=1 := by rw [prepared_index];exact hC
  have uSS : u.indices 2=k*k := by rw [prepared_index];exact hSS
  have uDS : u.indices 3=1 := by rw [prepared_index];exact hDS
  have uS : u.indices 15=B+2*(row*k+column) := by rw [prepared_index];exact hS
  have uO : u.indices 16=scratch n k r B := by rw [prepared_index];exact hO
  have hEntry : row*k+column<k*k := by
    have hh:=Nat.mul_le_mul_right k (show row+1≤k by omega)
    nlinarith only [hh,hColumn]
  have hSeparate : B+2*(row*k+column)+samples r*(2*(k*k))≤scratch n k r B := by
    have hs:=scatter_coarse_end n k r B (row*k+column) hEntry
    have ht:=stable_evaluations_before_scratch n k r B
    nlinarith only [hs,ht.1,ht.2]
  have hSquare : 1≤k*k := by
    have hk : 0<k := by omega
    exact Nat.succ_le_of_lt (Nat.mul_pos hk hk)
  obtain ⟨tc,raw,hRun,hHalt,_hPc,hClock,hCopied,_hCount,_hCols,_hOutput,_hEnd,hMemory,hIndex,hReal⟩:=
    NLAStridedRowCopyExecution.rowCopyProgram_correct (samples r) 1 (k*k) 1
      (B+2*(row*k+column)) (scratch n k r B) {u with pc:=0} rfl uR uC uSS uDS uS uO
      hSquare le_rfl (Or.inl hSeparate)
  let final:=callResult radix 10 11 raw
  have hCall : execute (scalarEntryProgram radix) (tc+1) u=some final :=
    execute_call radix 10 11 NLAStridedRowCopyProgram.rowCopyProgram (by decide) rfl u raw rfl tc hRun hHalt
  have hGF : Geometry n k r row column lambda left right B final := by
    apply geometry_transfer n k r row column lambda left right B u final hG
    intro i hi
    exact hIndex i (by simp [geometryAddresses] at hi;omega)
  have hCopy : NLAStridedRowCopyData.Copied initial.memory raw.memory (k*k) 1
      (B+2*(row*k+column)) (scratch n k r B) (samples r) 1 := by
    change NLAStridedRowCopyData.Copied u.memory raw.memory (k*k) 1
      (B+2*(row*k+column)) (scratch n k r B) (samples r) 1 at hCopied
    rwa [hUMemory] at hCopied
  refine ⟨7+(tc+1),final,?_,rfl,hGF,?_,?_,?_,?_,?_,?_,by omega⟩
  · rw [execute_add,hSetup,Option.bind_some];exact hCall
  · intro j hj
    change readComplex raw.memory (scratch n k r B) j=_
    have hw:=copied_complex initial.memory raw.memory (samples r) 1 (k*k) 1
      (B+2*(row*k+column)) (scratch n k r B) j 0 hCopy hj (by decide)
    simpa only [Nat.mul_one,Nat.add_zero,complex_source_shift,matrix_entry_stride] using hw
  · intro x hx
    exact (hMemory x (by simpa only [Nat.mul_one,Nat.mul_comm] using hx)).trans (congrFun hUMemory x)
  · intro i hi
    apply (hIndex i (by omega)).trans
    change u.indices i=initial.indices i
    apply prepared_high
    intro a ha
    have hd : ∀ a∈gatherAssignments,destination a<43700:=by simp [gatherAssignments,destination]
    have hda:=hd a ha
    omega
  · have hKeep : programKeepsIndex NLAStridedRowCopyProgram.rowCopyProgram 17 := by
      unfold programKeepsIndex
      decide
    have hh:=execute_keeps_index NLAStridedRowCopyProgram.rowCopyProgram 17 tc {u with pc:=0} raw hKeep hRun
    change raw.indices 17=initial.indices 17
    exact hh.trans (prepared_high radix 9 10 gatherAssignments initial 17 (by simp [gatherAssignments,destination]))
  · change raw.indices 42319=initial.indices 42319
    exact (hIndex 42319 (by decide)).trans
      (prepared_high radix 9 10 gatherAssignments initial 42319 (by simp [gatherAssignments,destination]))
  · intro i hi
    exact (hReal i hi).trans (congrFun hUReals i)

end NLAFFTClientReferenceCauchyQueryScalarEntry
