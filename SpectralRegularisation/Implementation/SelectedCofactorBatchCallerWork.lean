module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchCaller
open DeterministicSpectralRegularisation
open NLASelectedCofactorBatchProgram NLASelectedCofactorBatchContract

structure CallerOutput (before after : Program) (stop : Instruction)
    (column : Bool) (k count table output ticks : ℕ) (initial final : MachineState) : Prop where
  execution : execute (embedProgram before (batchProgram column) after stop) ticks initial=some final
  target : (embedProgram before (batchProgram column) after stop)[final.pc]?=some stop
  result : Result column k count table output initial final
  clock : ticks≤NLASelectedCofactorBatchProgram.clock count k

theorem batchProgram_in_caller (before after : Program) (stop : Instruction)
    (column : Bool) (k count table output : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (hk : s.indices 56000=k) (hc : s.indices 56001=count)
    (ht : s.indices 56002=table) (ho : s.indices 56003=output)
    (hSep : table+2*count*k*k≤output) :
    ∃ticks final,CallerOutput before after stop column k count table output ticks s final := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,final,he,hh,hb,hr⟩:=NLASelectedCofactorBatchRoot.batchProgram_correct
    column k count table output initial rfl hk hc ht ho hSep
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hemb:=embedProgram_execute before (batchProgram column) after stop ticks initial final he
  rw [hs] at hemb
  refine ⟨ticks,relocateState before.length final,hemb,
    embedProgram_halt_target before (batchProgram column) after stop final hh,?_,hb⟩
  refine ⟨?_,hr.values,hr.memoryFrame,hr.indexFrame,hr.realFrame⟩
  exact ⟨hr.returned.rows,hr.returned.columns,hr.returned.outputPointer,
    hr.returned.rowEnd,hr.returned.workspaceEnd,hr.returned.fullEnd,hr.returned.scratchStart⟩

end NLASelectedCofactorBatchCaller
