module

public import SpectralRegularisation.Implementation.QuotientProductBaseZeroWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductBaseCopy
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAQuotientProductBaseProgram NLAQuotientProductBaseCalls
open NLAQuotientProductBaseCached NLAQuotientProductBaseData

theorem copy_phase (N a b output temp : ℕ) (initial s : MachineState)
    (hp : s.pc=address 4) (hTemp : output+4*N ≤ temp) (hc : Cached N a b output temp s)
    (hw : Window N a b temp (2*N) initial s) :
    ∃ticks final,execute baseProgram ticks s=some final ∧ Halted baseProgram final ∧
      final.pc=address 7 ∧ Result N a b output temp initial final ∧ ticks ≤ 22*N+20 := by
  let ready:=prepared 4 5 copyAssignments s
  have hPrep:=copy_prepared N a b output temp s hc
  have hcReady : Cached N a b output temp ready :=
    cached_transfer _ _ _ _ _ (run copyAssignments s) ready hPrep.1
      (fun i _=>congrFun (prepared_indices 4 5 copyAssignments s) i)
  have hReady : Window N a b temp (2*N) initial ready := by
    apply window_transfer _ _ _ _ _ initial s ready hw (prepared_memory 4 5 copyAssignments s)
    · intro i hi
      rw [prepared_indices]
      exact assignments_high copyAssignments (Or.inr (Or.inr (Or.inl rfl))) s i hi
    · intro i _
      exact congrFun (prepared_reals 4 5 copyAssignments s) i
  have hData : ready.indices 0=2*N ∧ ready.indices 16=temp ∧ ready.indices 17=output ∧ ready.indices 20=1 := by
    simpa only [ready,prepared_indices] using hPrep.2
  obtain ⟨ticks,z,he,hh,_hzpc,hv,hf,_hcount,hi,hr,ht⟩:=
    NLAToomStridedGather.gatherProgram_correct (2*N) temp output 1 {ready with pc:=0}
      rfl hData.1 hData.2.1 hData.2.2.1 hData.2.2.2 (by omega) (Or.inl (by omega))
  let copied:=callResult 5 6 z
  have hCopiedMemory : copied.memory=z.memory := callResult_memory 5 6 z
  have hCopiedIndices : copied.indices=z.indices := callResult_indices 5 6 z
  have hCopiedReals : copied.registers=z.registers := callResult_reals 5 6 z
  have hcCopied : Cached N a b output temp copied :=
    cached_transfer _ _ _ _ _ ready copied hcReady
      (fun i hii=>(congrFun hCopiedIndices i).trans (hi i (by omega)))
  let final:=prepared 6 7 returnAssignments copied
  have eReady : execute baseProgram 5 s=some ready := setup_execution 4 5 copyAssignments (by decide) rfl s hp
  have eCopy : execute baseProgram (ticks+1) ready=some copied :=
    execute_call 5 6 NLAToomStridedGather.gatherProgram (by decide) rfl ready z rfl ticks he hh
  have eReturn : execute baseProgram 6 copied=some final :=
    setup_execution 6 7 returnAssignments (by decide) rfl copied rfl
  have hResult : Result N a b output temp initial final := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [final,prepared_indices] using return_ready N a b output temp copied hcCopied
    · intro i hii
      rw [show final.memory=copied.memory from prepared_memory 6 7 returnAssignments copied,hCopiedMemory]
      have hcopy : readComplex z.memory output i=readComplex ready.memory temp i := by
        simpa only [readComplex,NLAToomStridedGather.complexWord,Nat.one_mul] using hv i hii
      exact hcopy.trans (hReady.values i hii)
    · intro x hx
      rw [show final.memory=copied.memory from prepared_memory 6 7 returnAssignments copied,hCopiedMemory]
      have hxOut : x<output ∨ output+4*N ≤ x := hx.1
      exact (hf x (by omega)).trans (hReady.memoryFrame x hx.2)
    · intro i hii
      rw [show final.indices=(run returnAssignments copied).indices from prepared_indices 6 7 returnAssignments copied,
        assignments_high returnAssignments (Or.inr (Or.inr (Or.inr rfl))) copied i hii,
        hCopiedIndices,hi i (by omega)]
      exact hReady.indexFrame i hii
    · intro i hii
      rw [show final.registers=copied.registers from prepared_reals 6 7 returnAssignments copied,
        hCopiedReals,hr i (by omega)]
      exact hReady.realFrame i hii
  refine ⟨5+(ticks+1)+6,final,?_,program_halted final rfl,rfl,hResult,by omega⟩
  rw [execute_add,execute_add,eReady,Option.bind_some,eCopy,Option.bind_some,eReturn]

end NLAQuotientProductBaseCopy
