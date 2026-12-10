module

/- Actual annulus query followed by the three field instructions computing
   its midpoint. The intervening return copy is charged as a fourth step. -/
public import SpectralRegularisation.Implementation.AnnulusQueryCallerWork
public import SpectralRegularisation.Implementation.AnnulusMidpointMachineWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusMidpointProgram
open DeterministicSpectralRegularisation NLAAnnulusQueryProgram NLAAnnulusMidpointMachine

def queryPrefix (radix : ℕ) : Program :=
  (annulusQueryProgram radix).map
    (relocateInstruction 0 (.copy 0 0 (annulusQueryProgram radix).length))

def midpointQueryProgram (radix : ℕ) : Program :=
  embedProgram [] (annulusQueryProgram radix)
    (midpointProgram.map (relocateInstruction (annulusQueryProgram radix).length .halt))
    (.copy 0 0 (annulusQueryProgram radix).length)

theorem queryPrefix_length (radix : ℕ) :
    (queryPrefix radix).length=(annulusQueryProgram radix).length := by
  simp [queryPrefix]

theorem midpointQueryProgram_eq (radix : ℕ) :
    midpointQueryProgram radix=embedProgram (queryPrefix radix) midpointProgram [] .halt := by
  simp [midpointQueryProgram,embedProgram,queryPrefix]

theorem midpointQueryProgram_length (radix : ℕ) :
    (midpointQueryProgram radix).length=(annulusQueryProgram radix).length+4 := by
  simp [midpointQueryProgram,embedProgram,midpointProgram_length]

theorem midpointQueryProgram_size (radix : ℕ) :
    (midpointQueryProgram radix).length=
      (NLAReadOnlyRadiiProgram.readOnlyRadiiProgram radix).length+78 := by
  rw [midpointQueryProgram_length,annulusQueryProgram_size]

theorem finish_query (radix : ℕ) (initial result : MachineState) (ticks : ℕ)
    (hRun : execute (annulusQueryProgram radix) ticks initial=some result)
    (hHalt : Halted (annulusQueryProgram radix) result) :
    ∃ final,execute (midpointQueryProgram radix) (ticks+4) initial=some final ∧
      Halted (midpointQueryProgram radix) final ∧
      final.pc=(annulusQueryProgram radix).length+3 ∧
      final.registers 2=(result.registers 0+result.registers 1)/2 ∧
      final.memory=result.memory ∧ final.indices=result.indices ∧
      (∀ i,i≠2 → i≠3 → final.registers i=result.registers i) := by
  have hZero (s : MachineState) : relocateState 0 s=s := by
    simp [relocateState]
  let after := midpointProgram.map (relocateInstruction (annulusQueryProgram radix).length .halt)
  let stop : Instruction := .copy 0 0 (annulusQueryProgram radix).length
  have hQuery := embedProgram_execute [] (annulusQueryProgram radix) after stop ticks initial result hRun
  simp only [List.length_nil,hZero] at hQuery
  have hFetch := embedProgram_halt_target [] (annulusQueryProgram radix) after stop result hHalt
  simp only [List.length_nil,hZero] at hFetch
  let ready : MachineState := {result with pc:=(annulusQueryProgram radix).length}
  have hReturn : execute (midpointQueryProgram radix) 1 result=some ready := by
    change execute (embedProgram [] (annulusQueryProgram radix) after stop) 1 result=some ready
    simp [execute,step,hFetch,stop,ready,Function.update_eq_self]
  obtain ⟨final,hMid,hStop,hPc,hValue,hMemory,hIndices,hRegisters⟩ :=
    midpointProgram_in_caller (queryPrefix radix) [] .halt ready
      (by simp [ready,queryPrefix_length])
  rw [←midpointQueryProgram_eq] at hMid hStop
  have hFull : execute (midpointQueryProgram radix) (ticks+4) initial=some final := by
    rw [show ticks+4=ticks+1+3 by omega,execute_add,execute_add]
    change ((execute (embedProgram [] (annulusQueryProgram radix) after stop) ticks initial).bind
      (execute (midpointQueryProgram radix) 1)).bind (execute (midpointQueryProgram radix) 3)=some final
    rw [hQuery,Option.bind_some,hReturn,Option.bind_some,hMid]
  exact ⟨final,hFull,hStop,by simpa only [queryPrefix_length] using hPc,
    hValue,hMemory,hIndices,hRegisters⟩

end NLAAnnulusMidpointProgram
end
