module

public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeDataWork

@[expose] public section

noncomputable section
namespace NLAOrdinaryRectangularTransposeCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomStridedGather
  NLAOrdinaryRectangularTransposeProgram NLAOrdinaryRectangularTransposeSetup NLAOrdinaryRectangularTransposeData

theorem gather_trace (rows cols source output j : ℕ) (hj : j<cols)
    (hSeparate : Separated rows cols source output) (s : MachineState) (hpc : s.pc=address 3)
    (hCount : s.indices 0=rows) (hSource : s.indices 16=columnSource source j)
    (hOutput : s.indices 17=rowOutput rows output j) (hStride : s.indices 20=cols) :
    ∃ ticks final,execute transposeProgram ticks s=some final ∧ final.pc=address 4 ∧
      (∀ i<rows,complexWord final.memory (rowOutput rows output j) i=
        complexWord s.memory (columnSource source j) (cols*i)) ∧
      (∀ x,(x<rowOutput rows output j ∨ rowOutput rows output j+2*rows≤x) → final.memory x=s.memory x) ∧
      (∀ r,7≤r → final.indices r=s.indices r) ∧
      (∀ r,1≤r → final.registers r=s.registers r) ∧ ticks≤11*rows+9 := by
  obtain ⟨t,result,hRun,hHalt,hPc,hWords,hMemory,hCountOut,hIndices,hRegisters,hClock⟩ :=
    gatherProgram_correct rows (columnSource source j) (rowOutput rows output j) cols
      {s with pc := 0} rfl hCount hSource hOutput hStride (by omega)
      (current_gather_separated rows cols source output j hj hSeparate)
  exact ⟨t+1,callResult 3 4 result,
    execute_call 3 4 gatherProgram (by decide) rfl s result hpc t hRun hHalt,
    rfl,hWords,hMemory,hIndices,hRegisters,by omega⟩

theorem prepared_cache (b next rows cols source output j : ℕ) (args : List Assignment)
    (s : MachineState) (h : Cache rows cols source output j s)
    (hDest : ∀ a∈args,destination a<3200) : Cache rows cols source output j (prepared b next args s) := by
  have hKeep (r : ℕ) (hr : 3200≤r) : (prepared b next args s).indices r=s.indices r := by
    apply prepared_index
    intro a ha
    have hA := hDest a ha
    omega
  exact ⟨⟨(hKeep 3200 (by decide)).trans h.rowCount,(hKeep 3201 (by decide)).trans h.columnCount,
    (hKeep 3202 (by decide)).trans h.sourceBase,(hKeep 3203 (by decide)).trans h.outputBase⟩,
    (hKeep 3230 (by decide)).trans h.counter,(hKeep 3231 (by decide)).trans h.one,
    (hKeep 3232 (by decide)).trans h.two,(hKeep 3233 (by decide)).trans h.inputStride,
    (hKeep 3234 (by decide)).trans h.outputStride,(hKeep 3235 (by decide)).trans h.currentSource,
    (hKeep 3236 (by decide)).trans h.currentOutput⟩

theorem cache_transfer (rows cols source output j : ℕ) {s t : MachineState}
    (h : Cache rows cols source output j s) (hKeep : ∀ r,7≤r → t.indices r=s.indices r) :
    Cache rows cols source output j t :=
  ⟨⟨(hKeep 3200 (by decide)).trans h.rowCount,(hKeep 3201 (by decide)).trans h.columnCount,
    (hKeep 3202 (by decide)).trans h.sourceBase,(hKeep 3203 (by decide)).trans h.outputBase⟩,
    (hKeep 3230 (by decide)).trans h.counter,(hKeep 3231 (by decide)).trans h.one,
    (hKeep 3232 (by decide)).trans h.two,(hKeep 3233 (by decide)).trans h.inputStride,
    (hKeep 3234 (by decide)).trans h.outputStride,(hKeep 3235 (by decide)).trans h.currentSource,
    (hKeep 3236 (by decide)).trans h.currentOutput⟩

end NLAOrdinaryRectangularTransposeCalls
