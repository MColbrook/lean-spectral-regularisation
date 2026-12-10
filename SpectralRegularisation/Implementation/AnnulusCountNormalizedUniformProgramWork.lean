module

/- Separately versioned count-slot normalization. Reuses ROOT AnnulusUniformTriageProgramWork
static control, proof architecture and mathematical contracts with attribution.
Only the imported triage kernel is replaced by its proved tail-normalized version;
all original ROOT source files stay byte-identical. No duplicate old math credit. -/
/- One finite program: compute the source target counts from the ordinary
   degree, then run raw-polynomial triage. Both conditional parameter halts
   transfer to the same raw-query entry. All return controls are charged. -/
public import SpectralRegularisation.Implementation.AnnulusTargetCountMachineWork
public import SpectralRegularisation.Implementation.AnnulusCountNormalizedProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusCountNormalizedUniformProgram
open DeterministicSpectralRegularisation NLAAnnulusTargetCountMachine NLAAnnulusCountNormalizedProgram

def firstCode : Program := targetProgram.map (relocateInstruction 0 (.copy 0 0 targetProgram.length))
def secondCode (radix : ℕ) : Program := (triageProgram radix).map
  (relocateInstruction targetProgram.length (.copy 0 0 (targetProgram.length+(triageProgram radix).length)))
def uniformProgram (radix : ℕ) : Program := firstCode++secondCode radix++[.halt]

theorem first_embed (radix : ℕ) : uniformProgram radix=
    embedProgram [] targetProgram (secondCode radix++[.halt]) (.copy 0 0 targetProgram.length) := by
  simp [uniformProgram,firstCode,embedProgram,List.append_assoc]

theorem second_embed (radix : ℕ) : uniformProgram radix=
    embedProgram firstCode (triageProgram radix) [.halt]
      (.copy 0 0 (targetProgram.length+(triageProgram radix).length)) := by
  simp [uniformProgram,firstCode,secondCode,embedProgram,List.append_assoc]

theorem uniformProgram_size (radix : ℕ) : (uniformProgram radix).length=
    (NLAReadOnlyRadiiProgram.readOnlyRadiiProgram radix).length+166 := by
  simp [uniformProgram,firstCode,secondCode,targetProgram_length,triageProgram_size] <;> omega

theorem first_call (radix : ℕ) (initial result : MachineState) (ticks : ℕ)
    (hRun : execute targetProgram ticks initial=some result) (hHalt : Halted targetProgram result) :
    execute (uniformProgram radix) (ticks+1) initial=some {result with pc:=targetProgram.length} := by
  have hTrace := embedProgram_execute [] targetProgram (secondCode radix++[.halt])
    (.copy 0 0 targetProgram.length) ticks initial result hRun
  rw [←first_embed radix] at hTrace
  have hZero (s : MachineState) : relocateState 0 s=s := by simp [relocateState]
  simp only [List.length_nil,hZero] at hTrace
  have hFetch := embedProgram_halt_target [] targetProgram (secondCode radix++[.halt])
    (.copy 0 0 targetProgram.length) result hHalt
  rw [←first_embed radix] at hFetch
  simp only [List.length_nil,hZero] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simp [execute,step,hFetch]

theorem second_call (radix : ℕ) (initial result : MachineState) (hpc : initial.pc=targetProgram.length)
    (ticks : ℕ) (hRun : execute (triageProgram radix) ticks {initial with pc:=0}=some result)
    (hHalt : Halted (triageProgram radix) result) :
    execute (uniformProgram radix) (ticks+1) initial=some
      {result with pc:=targetProgram.length+(triageProgram radix).length} := by
  let start : MachineState := {initial with pc:=0}
  have hStart : relocateState firstCode.length start=initial := by
    simp only [firstCode,List.length_map]
    change {initial with pc:=targetProgram.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute firstCode (triageProgram radix) [.halt]
    (.copy 0 0 (targetProgram.length+(triageProgram radix).length)) ticks start result hRun
  rw [←second_embed radix,hStart] at hTrace
  have hFetch := embedProgram_halt_target firstCode (triageProgram radix) [.halt]
    (.copy 0 0 (targetProgram.length+(triageProgram radix).length)) result hHalt
  rw [←second_embed radix] at hFetch
  change (uniformProgram radix)[firstCode.length+result.pc]?=
    some (.copy 0 0 (targetProgram.length+(triageProgram radix).length)) at hFetch
  have hReturn : execute (uniformProgram radix) 1 (relocateState firstCode.length result)=
      some {result with pc:=targetProgram.length+(triageProgram radix).length} := by
    simp [execute,step,hFetch,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem uniformProgram_halted (radix : ℕ) (s : MachineState)
    (hpc : s.pc=targetProgram.length+(triageProgram radix).length) : Halted (uniformProgram radix) s := by
  change (uniformProgram radix)[s.pc]?=some .halt
  rw [hpc]
  simpa only [uniformProgram,firstCode,secondCode,List.length_map,List.length_append] using
    instruction_at_prefix (firstCode++secondCode radix) [] .halt

end NLAAnnulusCountNormalizedUniformProgram
end
