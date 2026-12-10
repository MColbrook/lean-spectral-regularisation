module

public import SpectralRegularisation.Implementation.NaturalCeilLogWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Ordinary m30000 -> J30020=2+clog2(100*(m+3)). The existing eight-entry
ceil-log loop executes inside this fixed fourteen-entry program. No logarithm
or precomputed depth is an input. Scratch100..105 and30021..30023 are declared. -/
noncomputable section
set_option autoImplicit false
namespace NLAAnnulusChainDepthMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalCeilLog

def setupAssignments : List Assignment := [
  .literal 30021 3,.add 30022 30000 30021,.literal 30023 100,
  .mul 105 30022 30023,.literal 30021 2]

def depthProgram : Program := embedProgram (code setupAssignments 0)
  ceilLogProgram [.halt] (.indexAdd 30020 100 30021 13)

def depthReturned (s : MachineState) : MachineState :=
  {s with pc:=13,indices:=Function.update s.indices 30020 (s.indices 100+s.indices 30021)}

theorem depthProgram_length : depthProgram.length=14 := by
  simp [depthProgram,embedProgram,code_length,setupAssignments,ceilLogProgram_length]

theorem depthProgram_halted (s : MachineState) (hpc : s.pc=13) : Halted depthProgram s := by
  simp [Halted,hpc,depthProgram,embedProgram,code,setupAssignments,ceilLogProgram,
    relocateInstruction,instruction]

theorem setup_frame (s : MachineState) (i : ℕ)
    (hi : i∉[105,30021,30022,30023]) :
    (run setupAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp [setupAssignments] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp_all [destination]

theorem depth_setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute depthProgram 5 s=some (run setupAssignments s) := by
  have h:=code_execute setupAssignments []
    (ceilLogProgram.map (relocateInstruction (code setupAssignments 0).length
      (.indexAdd 30020 100 30021 13))++[.halt]) s hpc
  rw [show setupAssignments.length=5 by rfl] at h
  simpa only [depthProgram,embedProgram,List.nil_append,List.length_nil,List.append_assoc] using h

theorem depthProgram_correct (m : ℕ) (s : MachineState) (hpc : s.pc=0)
    (hM : s.indices 30000=m) :
    ∃ final,execute depthProgram (3*Nat.clog 2 (100*(m+3))+11) s=some final ∧
      Halted depthProgram final ∧ final.pc=13 ∧
      final.indices 30020=2+Nat.clog 2 (100*(m+3)) ∧
      final.indices 30000=m ∧ final.indices 0=s.indices 0 ∧ final.indices 15=s.indices 15 ∧
      final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ i,i∉[100,102,103,104,105,30020,30021,30022,30023] → final.indices i=s.indices i) := by
  let ready:=run setupAssignments s
  have hReadyPc : ready.pc=(code setupAssignments 0).length := by
    dsimp [ready]
    rw [run_pc,hpc]
    simp [code_length]
  have hInput : ready.indices 105=100*(m+3) := by
    simp [ready,setupAssignments,run,applyAssignment,destination,value,hM,Nat.mul_comm]
  have hTwo : ready.indices 30021=2 := by
    simp [ready,setupAssignments,run,applyAssignment,destination,value]
  obtain ⟨middle,hCall,hFetch,hMidPc,hK,_,_,_,_,_,_,hMemory,hRegisters,hIndices⟩:=
    ceilLogProgram_in_caller (code setupAssignments 0) [.halt]
      (.indexAdd 30020 100 30021 13) (100*(m+3)) ready hReadyPc hInput
  have hTwoMid : middle.indices 30021=2 :=
    (hIndices 30021 (by decide) (by decide) (by decide) (by decide)).trans hTwo
  have hReturn : execute depthProgram 1 middle=some (depthReturned middle) := by
    simp [execute,step,hFetch,depthProgram,depthReturned]
  have hAll:=NLAScalarTrialSelector.execute_trans depthProgram 5
    (3*Nat.clog 2 (100*(m+3))+5+1) s ready (depthReturned middle)
    (depth_setup_execute s hpc)
    (NLAScalarTrialSelector.execute_trans depthProgram _ 1 ready middle
      (depthReturned middle) hCall hReturn)
  have hFrame : ∀ i,i∉[100,102,103,104,105,30020,30021,30022,30023] →
      (depthReturned middle).indices i=s.indices i := by
    intro i hi
    have hn : i≠100 ∧ i≠102 ∧ i≠103 ∧ i≠104 ∧ i≠30020 := by
      simp only [List.mem_cons,List.mem_singleton,not_or] at hi
      tauto
    have hs : i∉[105,30021,30022,30023] := by
      simp only [List.mem_cons,List.mem_singleton,not_or] at hi ⊢
      tauto
    have hMid:=hIndices i hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
    simpa [depthReturned,Function.update_of_ne hn.2.2.2.2] using
      hMid.trans (setup_frame s i hs)
  refine ⟨depthReturned middle,?_,depthProgram_halted _ rfl,rfl,?_,
    (hFrame 30000 (by decide)).trans hM,hFrame 0 (by decide),hFrame 15 (by decide),
    hMemory.trans (run_memory _ _),hRegisters.trans (run_reals _ _),hFrame⟩
  · simpa only [show 5+(3*Nat.clog 2 (100*(m+3))+5+1)=
        3*Nat.clog 2 (100*(m+3))+11 by omega] using hAll
  · simp [depthReturned,hK,hTwoMid,Nat.add_comm]

theorem depthProgram_in_caller (before after : Program) (stop : Instruction)
    (m : ℕ) (s : MachineState) (hpc : s.pc=before.length) (hM : s.indices 30000=m) :
    ∃ final,execute (embedProgram before depthProgram after stop)
      (3*Nat.clog 2 (100*(m+3))+11) s=some final ∧
      (embedProgram before depthProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+13 ∧ final.indices 30020=2+Nat.clog 2 (100*(m+3)) ∧
      final.indices 30000=m ∧ final.indices 0=s.indices 0 ∧ final.indices 15=s.indices 15 ∧
      final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ i,i∉[100,102,103,104,105,30020,30021,30022,30023] → final.indices i=s.indices i) := by
  obtain ⟨t,he,hh,hp,hRest⟩:=depthProgram_correct m {s with pc:=0} rfl hM
  have hs : relocateState before.length {s with pc:=0}=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have h:=embedProgram_execute before depthProgram after stop
    (3*Nat.clog 2 (100*(m+3))+11) {s with pc:=0} t he
  rw [hs] at h
  exact ⟨relocateState before.length t,h,embedProgram_halt_target before _ after stop t hh,
    congrArg (before.length+·) hp,hRest⟩

end NLAAnnulusChainDepthMachine
end
