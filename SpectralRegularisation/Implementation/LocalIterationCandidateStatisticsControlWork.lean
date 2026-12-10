module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsProgramWork

@[expose] public section

/-! Attributed ordinary block relocation and charged loop control. Both
large imported kernels remain abstract while list lengths are proved. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem kernel_block_length (transpose body : Program) (b : ℕ) (hb : b<7) :
    (kernelBlock transpose body b).length=(kernelBlockLengths transpose body).getD b 0 := by
  interval_cases b <;> simp [kernelBlock,kernelCall,kernelBlockLengths]

theorem kernel_before_length (transpose body : Program) (b : ℕ) (hb : b<7) :
    (kernelBefore transpose body b).length=kernelAddress transpose body b := by
  interval_cases b <;>
    simp [kernelBefore,kernelAddress,List.range_succ,kernel_block_length,kernelBlockLengths]

theorem kernel_root_split (transpose body : Program) (b : ℕ) (hb : b<7) :
    (List.range 7).flatMap (kernelBlock transpose body)=kernelBefore transpose body b++
      kernelBlock transpose body b++kernelAfter transpose body b := by
  interval_cases b <;> simp [kernelBefore,kernelAfter,List.range_succ,List.append_assoc]

theorem block_length (b : ℕ) (hb : b<7) : (block b).length=blockLengths.getD b 0 :=
  kernel_block_length NLAOrdinaryRectangularTransposeProgram.transposeProgram bodyProgram b hb

theorem root_split (b : ℕ) (hb : b<7) :
    statisticsProgram=beforeBlocks b++block b++afterBlocks b :=
  kernel_root_split NLAOrdinaryRectangularTransposeProgram.transposeProgram bodyProgram b hb

theorem beforeBlocks_length (b : ℕ) (hb : b<7) : (beforeBlocks b).length=address b :=
  kernel_before_length NLAOrdinaryRectangularTransposeProgram.transposeProgram bodyProgram b hb

theorem root_at_call (b next : ℕ) (kernel : Program) (hb : b<7)
    (hBlock : block b=call b next kernel) :
    statisticsProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [root_split b hb,hBlock]
  simp only [call,kernelCall,address,embedProgram,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<7)
    (hBlock : block b=call b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute statisticsProgram (ticks+1) initial=some (callResult b next result) := by
  let source : MachineState:={initial with pc:=0}
  have hStart : relocateState (beforeBlocks b).length source=initial := by
    rw [beforeBlocks_length b hb]
    change {initial with pc:=address b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) ticks source result he
  rw [←root_at_call b next kernel hb hBlock,hStart] at hTrace
  have hFetch:=embedProgram_halt_target (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) result hh
  rw [←root_at_call b next kernel hb hBlock] at hFetch
  change statisticsProgram[(beforeBlocks b).length+result.pc]?=some (.copy 0 0 (address next)) at hFetch
  have hReturn : execute statisticsProgram 1 (relocateState (beforeBlocks b).length result)=
      some (callResult b next result) := by
    simp [execute,step,hFetch,callResult,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem guard_execute (t : MachineState) (hpc : t.pc=address 2) :
    execute statisticsProgram 1 t=some (guarded t) := by
  have hFetch : statisticsProgram[address 2]?=
      some (.indexBranchLT 113616 113600 (address 3) (address 5)) := by
    rw [root_split 2 (by decide),←beforeBlocks_length 2 (by decide)]
    simpa only [block,kernelBlock,address,List.append_assoc,List.singleton_append] using
      instruction_at_prefix (beforeBlocks 2) (afterBlocks 2)
        (.indexBranchLT 113616 113600 (address 3) (address 5))
  simp [execute,step,hpc,hFetch,guarded]

theorem root_halted (t : MachineState) (hpc : t.pc=address 6) : Halted statisticsProgram t := by
  change statisticsProgram[t.pc]?=some .halt
  rw [hpc,root_split 6 (by decide),←beforeBlocks_length 6 (by decide)]
  simpa only [block,kernelBlock,address,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 6) (afterBlocks 6) .halt

theorem prepared_memory (b next : ℕ) (args : List Assignment) (t : MachineState) :
    (prepared b next args t).memory=t.memory := run_memory _ _

theorem prepared_registers (b next : ℕ) (args : List Assignment) (t : MachineState) :
    (prepared b next args t).registers=t.registers := run_reals _ _

theorem prepared_index (b next : ℕ) (args : List Assignment) (t : MachineState)
    (i : ℕ) (hi : ∀ a∈args,i ≠ destination a) :
    (prepared b next args t).indices i=t.indices i := run_index_outside _ _ _ hi

theorem prepared_pc (b next : ℕ) (args : List Assignment) (t : MachineState) :
    (prepared b next args t).pc=address next := rfl

theorem setup_execution (b next : ℕ) (args : List Assignment) (hb : b<7)
    (hBlock : block b=call b next (program args)) (t : MachineState) (hp : t.pc=address b) :
    execute statisticsProgram (args.length+1) t=some (prepared b next args t) := by
  obtain ⟨he,hh,_⟩:=program_correct args {t with pc:=0} rfl
  exact execute_call b next (program args) hb hBlock t _ hp args.length he hh

theorem bodyClock_formula (n : ℕ) : bodyClock n=38*n+105 := by
  unfold bodyClock NLAGeneralRectangularProductProgram.clock
  ring

end NLALocalIterationCandidateStatisticsProgram
end
