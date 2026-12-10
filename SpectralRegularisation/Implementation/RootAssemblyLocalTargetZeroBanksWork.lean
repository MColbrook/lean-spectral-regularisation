module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetBankAllocationWork
public import SpectralRegularisation.Implementation.MemoryZeroWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def routeLocalZero:List Assignment:=[.literal 193246 0,.add 16 187530 193246,.sub 0 31 187530]
def zeroLocalBanks:=sequenceProgram (program routeLocalZero) NLAMemoryZero.zeroProgram
theorem zero_local_banks(a:MachineState)(pc:a.pc=0)(base:a.indices 187530≤a.indices 31):
    ∃ t f,execute zeroLocalBanks t a=some f ∧ Halted zeroLocalBanks f ∧
      t≤4*(a.indices 31-a.indices 187530)+9 ∧
      (∀ y,a.indices 187530≤y → y<a.indices 31 → f.memory y=0) ∧
      (∀ y,y<a.indices 187530 ∨ a.indices 31≤y → f.memory y=a.memory y) ∧
      (∀ j,4≤j → j≠16 → j≠193246 → f.indices j=a.indices j) ∧
      ∀ j,1≤j → f.registers j=a.registers j:=by
  have init:=program_correct routeLocalZero a pc
  let c:MachineState:={run routeLocalZero a with pc:=0}
  have cfg:c.indices 0=a.indices 31-a.indices 187530 ∧ c.indices 16=a.indices 187530:=by
    simp [c,routeLocalZero,run,applyAssignment,destination,value]
  have cm:c.memory=a.memory:=run_memory _ _
  have cr:c.registers=a.registers:=run_reals _ _
  have ci(j:ℕ)(lo:4≤j)(out:j≠16)(save:j≠193246):c.indices j=a.indices j:=by
    apply run_index_outside routeLocalZero a j
    intro op member bad
    have safe:j∉routeLocalZero.map destination:=by simp [routeLocalZero,destination];omega
    exact safe (List.mem_map.mpr ⟨op,member,bad.symm⟩)
  obtain ⟨t,f,ex,hf,_,price,words,frame,_,_,idx,reg⟩:=NLAMemoryZero.zeroProgram_correct _ _ c rfl cfg.1 cfg.2
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ init.1 init.2.1 ex,halted_sequence _ _ _ hf,
    by change 3+1+t≤_;omega,?_,fun y outside=>(frame y (by omega)).trans (congrFun cm y),
    fun j lo out save=>(idx j lo).trans (ci j lo out save),fun j lo=>(reg j lo).trans (congrFun cr j)⟩
  intro y left right
  change f.memory y=0
  simpa only [Nat.add_sub_of_le left] using words (y-a.indices 187530) (by omega)
end NLARootBatch.LocalTarget
end
