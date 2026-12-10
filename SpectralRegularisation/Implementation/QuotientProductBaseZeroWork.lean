module

public import SpectralRegularisation.Implementation.QuotientProductBaseMultiplyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductBaseZero
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientProductBaseProgram NLAQuotientProductBaseCalls
open NLAQuotientProductBaseCached NLAQuotientProductBaseData

theorem zero_phase (N a b output temp : ℕ) (initial s : MachineState)
    (hp : s.pc=address 2) (hN : 0<N) (hc : Cached N a b output temp s)
    (hw : Window N a b temp (2*N-1) initial s) :
    ∃ticks final,execute baseProgram ticks s=some final ∧ final.pc=address 4 ∧
      Cached N a b output temp final ∧ Window N a b temp (2*N) initial final ∧ ticks ≤ 17 := by
  let ready:=prepared 2 3 zeroAssignments s
  have hPrep:=zero_prepared N a b output temp s hc
  have hcReady : Cached N a b output temp ready :=
    cached_transfer _ _ _ _ _ (run zeroAssignments s) ready hPrep.1
      (fun i _=>congrFun (prepared_indices 2 3 zeroAssignments s) i)
  have hReady : Window N a b temp (2*N-1) initial ready := by
    apply window_transfer _ _ _ _ _ initial s ready hw (prepared_memory 2 3 zeroAssignments s)
    · intro i hi
      rw [prepared_indices]
      exact assignments_high zeroAssignments (Or.inr (Or.inl rfl)) s i hi
    · intro i _
      exact congrFun (prepared_reals 2 3 zeroAssignments s) i
  have hData : ready.indices 0=2 ∧ ready.indices 16=temp+(4*N-2) := by
    simpa only [ready,prepared_indices] using hPrep.2
  obtain ⟨ticks,z,he,hh,_hzpc,hz,hf,_hcount,hi,hr,ht⟩:=
    NLAZeroWordArray.zeroProgram_correct 2 (temp+(4*N-2)) {ready with pc:=0} rfl hData.1 hData.2
  let final:=callResult 3 4 z
  have hFinalMemory : final.memory=z.memory := callResult_memory 3 4 z
  have hFinalIndices : final.indices=z.indices := callResult_indices 3 4 z
  have hFinalReals : final.registers=z.registers := callResult_reals 3 4 z
  have eReady : execute baseProgram 3 s=some ready :=
    setup_execution 2 3 zeroAssignments (by decide) rfl s hp
  have eZero : execute baseProgram (ticks+1) ready=some final :=
    execute_call 3 4 NLAZeroWordArray.zeroProgram (by decide) rfl ready z rfl ticks he hh
  refine ⟨3+(ticks+1),final,?_,rfl,?_,?_,by omega⟩
  · rw [execute_add,eReady,Option.bind_some,eZero]
  · exact cached_transfer _ _ _ _ _ ready final hcReady
      (fun i hii=>(congrFun hFinalIndices i).trans (hi i (by omega)))
  · refine ⟨?_,?_,?_,?_⟩
    · rw [hFinalMemory]
      exact zeroed_last_values N temp (inputProduct N a b initial.memory) ready z hN
        (last_coefficient_zero N a b initial.memory hN) hReady.values hz hf
    · intro x hx
      rw [hFinalMemory]
      exact (zeroed_temp_frame N temp ready z hN hf x hx).trans (hReady.memoryFrame x hx)
    · intro i hii
      rw [hFinalIndices,hi i (by omega)]
      exact hReady.indexFrame i hii
    · intro i hii
      rw [hFinalReals,hr i (by omega)]
      exact hReady.realFrame i hii

end NLAQuotientProductBaseZero
