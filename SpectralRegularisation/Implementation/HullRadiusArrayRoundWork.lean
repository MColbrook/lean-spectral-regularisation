module

public import SpectralRegularisation.Implementation.HullRadiusArrayControlWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
namespace NLAHullRadiusArrayRound

open DeterministicSpectralRegularisation NLAHullWordStack NLAHullEdgeRadiusMachine
open NLAHullRadiusArrayControl NLARadiusEndpointBlockWriter NLARootRadiusEndpoints NLARootRadiusCost

def metadataIndices : List ℕ := [171,190,195,196,197,198,199,200]

/-- One complete actual outer iteration: load/compute/enclose, write every
    endpoint in the edge block, and pop exactly one hull vertex. -/
theorem arrayRound_correct (a b : WordVertex) (rest : List WordVertex)
    (stackBase N m B workBase leftBase rightBase : ℕ)
    (ha : 0 < a.2) (hb : 0 < b.2) (hab : a.1 < b.1) (hNPos : 0 < N) (hm : 2 ≤ m)
    (hCap : estimate a b N ≤ 64)
    (initial : MachineState) (hpc : initial.pc = 3) (hZero : initial.indices 192 = 0)
    (hTwo : initial.indices 200 = 2) (hCount : initial.indices 170 = (b :: a :: rest).length)
    (hStack : initial.indices 171 = stackBase) (hN : initial.indices 190 = N)
    (hM : initial.indices 195 = m) (hWork : initial.indices 196 = workBase) (hB : initial.indices 197 = B)
    (hLeft : initial.indices 198 = leftBase) (hRight : initial.indices 199 = rightBase)
    (hRep : StackRep initial.memory stackBase (b :: a :: rest)) :
    ∃ steps final, execute arrayProgram steps initial = some final ∧ final.pc = 3 ∧
      final.indices 170 = (a :: rest).length ∧ final.indices 192 = 0 ∧ final.indices 194 = 1 ∧
      (∀ i ∈ metadataIndices, final.indices i = initial.indices i) ∧
      (∀ address, (address < workBase ∨ workBase+(Nat.clog 2 (B+9)+1) ≤ address) →
        final.memory address = fillPairs initial.memory leftBase rightBase a.1 (b.1-a.1)
          (endpoints m B (estimate a b N)).1 (endpoints m B (estimate a b N)).2 address) ∧
      (∀ i, 203 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 227 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 11*(Nat.clog 2 (a.1+1)+Nat.clog 2 (b.1+1))+50+
        scalarCost (2*(b.1-a.1)*N) m B+6*(b.1-a.1) := by
  let entered : MachineState := {initial with pc := 4}
  have hNotShort : ¬ initial.indices 170 < initial.indices 200 := by
    simp only [hCount,hTwo,List.length_cons]; omega
  have hGuard : execute arrayProgram 1 initial = some entered := by
    simpa [hNotShort,entered] using guard_execute initial hpc
  have hReset := resetState_execute entered rfl hZero
  let ready := resetState entered
  obtain ⟨tr,radiused,hRadius,hRadiusStop,hRadiusPc,hAIndex,hBIndex,hWidth,hExponent,
      hL,hU,hMemory,hIx,hReg,hClock⟩ :=
    NLAHullEdgeRadiusIndices.radiusProgram_indices_in_caller arrayPrefix writerAfter (.indexLiteral 192 0 253)
      a b rest stackBase N m B workBase ha hb hab hNPos hm hCap ready rfl
      (by simpa [ready,resetState,entered] using hCount)
      (by simpa [ready,resetState,entered] using hStack)
      (by simpa [ready,resetState,entered] using hN)
      (by simp [ready,resetState,entered,hM]) (by simp [ready,resetState,entered,hB])
      (by simp [ready,resetState,entered,hWork]) hRep
  change execute arrayProgram tr ready = some radiused at hRadius
  have hRadiusPc' : radiused.pc = 252 := by simpa only [prefix_length] using hRadiusPc
  have hMetaRadius : ∀ i ∈ metadataIndices, radiused.indices i = initial.indices i := by
    intro i hi
    have hLo : 144 ≤ i := by simp only [metadataIndices,List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    have hNot : i ∉ indexScratch := by
      simp only [metadataIndices,List.mem_cons,List.not_mem_nil,or_false] at hi
      simp only [indexScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
      omega
    rw [hIx i hLo hNot]
    simp [ready,resetState,entered,Function.update_of_ne (by omega : i ≠ 125),
      Function.update_of_ne (by omega : i ≠ 140),Function.update_of_ne (by omega : i ≠ 141)]
  have hRadiusCount : radiused.indices 170 = (b :: a :: rest).length := by
    simpa [ready,resetState,entered] using (hIx 170 (by decide) (by decide)).trans hCount
  have hBridge := bridgeState_execute radiused hRadiusPc'
  let bridged := bridgeState radiused
  obtain ⟨written,hWriter,hWriterStop,hWriterPc,hCursor,hWrittenZero,hWrittenOne,
      hWrittenMemory,hWrittenRegisters,hWrittenIndices⟩ :=
    writerProgram_in_caller writerBefore [.halt] (.indexSub 170 170 194 3)
      a.1 b.1 leftBase rightBase hab.le bridged rfl
      (by simpa [bridged,bridgeState] using hAIndex)
      (by simpa [bridged,bridgeState] using hBIndex)
      (by simpa [bridged,bridgeState] using (hMetaRadius 198 (by decide)).trans hLeft)
      (by simpa [bridged,bridgeState] using (hMetaRadius 199 (by decide)).trans hRight)
  rw [← arrayProgram_as_writer] at hWriter
  have hWrittenPc' : written.pc = 262 := by simpa only [writerBefore_length] using hWriterPc
  have hPop := poppedState_execute written hWrittenPc' hWrittenOne
  let final := poppedState written
  have hFirst : execute arrayProgram (1+3) initial = some ready := by
    rw [execute_add,hGuard,Option.bind_some]; exact hReset
  have hThroughRadius : execute arrayProgram (1+3+tr) initial = some radiused := by
    rw [execute_add,hFirst,Option.bind_some]; exact hRadius
  have hThroughBridge : execute arrayProgram (1+3+tr+1) initial = some bridged := by
    rw [execute_add,hThroughRadius,Option.bind_some]; exact hBridge
  have hThroughWriter : execute arrayProgram (1+3+tr+1+(6*(b.1-a.1)+4)) initial = some written := by
    rw [execute_add,hThroughBridge,Option.bind_some]; exact hWriter
  have hTrace : execute arrayProgram (tr+6*(b.1-a.1)+10) initial = some final := by
    rw [show tr+6*(b.1-a.1)+10 = (1+3+tr+1+(6*(b.1-a.1)+4))+1 by omega,
      execute_add,hThroughWriter,Option.bind_some]
    exact hPop
  have hSpec : written.memory = fillPairs radiused.memory leftBase rightBase a.1 (b.1-a.1)
      (endpoints m B (estimate a b N)).1 (endpoints m B (estimate a b N)).2 := by
    simpa [bridged,bridgeState,hL,hU] using hWrittenMemory
  refine ⟨tr+6*(b.1-a.1)+10,final,hTrace,rfl,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · have hCountWritten := hWrittenIndices 170 (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [bridged,bridgeState,Function.update_of_ne (by decide : 170 ≠ 192)] at hCountWritten
    simp [final,poppedState,hCountWritten,hRadiusCount]
  · simpa [final,poppedState] using hWrittenZero
  · simpa [final,poppedState] using hWrittenOne
  · intro i hi
    have hNe170 : i ≠ 170 := by simp only [metadataIndices,List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    have hLo : 171 ≤ i := by simp only [metadataIndices,List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    have hWriterNot : i ≠ 192 ∧ i ≠ 193 ∧ i ≠ 194 ∧ i ≠ 201 ∧ i ≠ 202 := by
      simp only [metadataIndices,List.mem_cons,List.not_mem_nil,or_false] at hi; omega
    simp only [final,poppedState,Function.update_of_ne hNe170]
    rw [hWrittenIndices i hWriterNot.1 hWriterNot.2.1 hWriterNot.2.2.1 hWriterNot.2.2.2.1 hWriterNot.2.2.2.2]
    simp only [bridged,bridgeState,Function.update_of_ne hWriterNot.1]
    exact hMetaRadius i hi
  · intro address hOutside
    change written.memory address = _
    rw [hSpec]
    exact fillPairs_congr_on radiused.memory initial.memory
      (fun address => address < workBase ∨ workBase+(Nat.clog 2 (B+9)+1) ≤ address)
      (by intro address h; exact hMemory address h) leftBase rightBase a.1 (b.1-a.1)
      (endpoints m B (estimate a b N)).1 (endpoints m B (estimate a b N)).2 address hOutside
  · intro i hi
    simp only [final,poppedState,Function.update_of_ne (by omega : i ≠ 170)]
    rw [hWrittenIndices i (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [bridged,bridgeState,Function.update_of_ne (by omega : i ≠ 192)]
    rw [hIx i (by omega) (by simp only [indexScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]; omega)]
    simp [ready,resetState,entered,Function.update_of_ne (by omega : i ≠ 125),
      Function.update_of_ne (by omega : i ≠ 140),Function.update_of_ne (by omega : i ≠ 141)]
  · intro i hi
    change written.registers i = initial.registers i
    rw [hWrittenRegisters]
    exact hReg i (by omega) (by omega) (by omega)

end NLAHullRadiusArrayRound
end
