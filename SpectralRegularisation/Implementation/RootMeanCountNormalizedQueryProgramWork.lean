module

/- Separately versioned count-slot normalization. Reuses ROOT RootMeanQueryProgramWork
static control, proof architecture and mathematical contracts with attribution.
Only the imported triage kernel is replaced by its proved tail-normalized version;
all original ROOT source files stay byte-identical. No duplicate old math credit. -/
public import SpectralRegularisation.Implementation.RootMeanMachineWork
public import SpectralRegularisation.Implementation.AnnulusCountNormalizedUniformProgramWork

@[expose] public section

/-! Fixed coefficient-reader followed by the ordinary-degree annulus query.
The mean-to-query transfer costs one instruction and no centre is an input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootMeanCountNormalizedQueryProgram
open DeterministicSpectralRegularisation NLARootMeanMachine NLAAnnulusCountNormalizedUniformProgram

def meanCode : Program := meanProgram.map (relocateInstruction 0 (.copy 0 0 meanProgram.length))
def queryCode (radix : ℕ) : Program := (uniformProgram radix).map (relocateInstruction meanProgram.length .halt)
def meanQueryProgram (radix : ℕ) : Program := meanCode++queryCode radix

theorem mean_embed (radix : ℕ) : meanQueryProgram radix=
    embedProgram [] meanProgram (queryCode radix) (.copy 0 0 meanProgram.length) := by
  simp [meanQueryProgram,meanCode,embedProgram]

theorem query_embed (radix : ℕ) : meanQueryProgram radix=
    embedProgram meanCode (uniformProgram radix) [] .halt := by
  simp [meanQueryProgram,meanCode,queryCode,embedProgram]

theorem meanQueryProgram_size (radix : ℕ) : (meanQueryProgram radix).length=
    (NLAReadOnlyRadiiProgram.readOnlyRadiiProgram radix).length+181 := by
  simp [meanQueryProgram,meanCode,queryCode,meanProgram_length,uniformProgram_size] <;> omega

theorem mean_call (radix : ℕ) (initial result : MachineState) (ticks : ℕ)
    (hRun : execute meanProgram ticks initial=some result) (hHalt : Halted meanProgram result) :
    execute (meanQueryProgram radix) (ticks+1) initial=some {result with pc:=meanProgram.length} := by
  have hTrace:=embedProgram_execute [] meanProgram (queryCode radix)
    (.copy 0 0 meanProgram.length) ticks initial result hRun
  rw [←mean_embed radix] at hTrace
  have hZero (s : MachineState) : relocateState 0 s=s := by simp [relocateState]
  simp only [List.length_nil,hZero] at hTrace
  have hFetch:=embedProgram_halt_target [] meanProgram (queryCode radix)
    (.copy 0 0 meanProgram.length) result hHalt
  rw [←mean_embed radix] at hFetch
  simp only [List.length_nil,hZero] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simp [execute,step,hFetch]

theorem query_call (radix : ℕ) (initial result : MachineState) (hpc : initial.pc=meanProgram.length)
    (ticks : ℕ) (hRun : execute (uniformProgram radix) ticks {initial with pc:=0}=some result) :
    execute (meanQueryProgram radix) ticks initial=some (relocateState meanProgram.length result) := by
  have hStart : relocateState meanCode.length {initial with pc:=0}=initial := by
    simp only [meanCode,List.length_map]
    change {initial with pc:=meanProgram.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute meanCode (uniformProgram radix) [] .halt
    ticks {initial with pc:=0} result hRun
  rw [←query_embed radix,hStart] at hTrace
  simpa only [meanCode,List.length_map] using hTrace

theorem query_halted (radix : ℕ) (result : MachineState) (hHalt : Halted (uniformProgram radix) result) :
    Halted (meanQueryProgram radix) (relocateState meanProgram.length result) := by
  have hFetch:=embedProgram_halt_target meanCode (uniformProgram radix) [] .halt result hHalt
  rw [←query_embed radix] at hFetch
  simpa only [Halted,meanCode,List.length_map] using hFetch

end NLARootMeanCountNormalizedQueryProgram
end
