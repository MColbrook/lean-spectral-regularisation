module

public import SpectralRegularisation.Implementation.RootBatchFastReturnGateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

theorem counted_gate_repeats (body : Program) (a b : MachineState) (t : ℕ)
    (run : execute fastCountProgram t a=some b) (halt : Halted fastCountProgram b)
    (many : b.indices 107700<b.indices 114013) :
    ∃ f,execute (sequenceProgram fastCountProgram (returnGate body)) (t+2) a=some f ∧
      Halted (sequenceProgram fastCountProgram (returnGate body)) f ∧
      f.memory=b.memory ∧ f.indices=b.indices ∧ f.registers=b.registers := by
  let c:={b with pc:=1+body.length}
  have guard:=gate_repeats body {b with pc:=0} rfl many
  have middle : execute (returnGate body) 1 {b with pc:=0}=some c:=guard.1
  have stop : Halted (returnGate body) c:=guard.2
  exact ⟨relocateState fastCountProgram.length c,
    execute_sequence fastCountProgram (returnGate body) a b c t 1 run halt middle,
    halted_sequence fastCountProgram (returnGate body) c stop,rfl,rfl,rfl⟩

theorem counted_gate_adopts (body : Program) (a b f : MachineState) (t u : ℕ)
    (run : execute fastCountProgram t a=some b) (halt : Halted fastCountProgram b)
    (few : b.indices 114013≤b.indices 107700)
    (ex : execute body u {b with pc:=0}=some f) (hf : Halted body f) :
    let dest:=relocateState fastCountProgram.length (relocateState 1 f)
    execute (sequenceProgram fastCountProgram (returnGate body)) (t+2+u) a=some dest ∧
      Halted (sequenceProgram fastCountProgram (returnGate body)) dest := by
  let c:=relocateState 1 f
  have guard:=gate_adopts body {b with pc:=0} f u rfl few ex hf
  have middle : execute (returnGate body) (1+u) {b with pc:=0}=some c:=guard.1
  have stop : Halted (returnGate body) c:=guard.2
  have all:=execute_sequence fastCountProgram (returnGate body) a b c t (1+u) run halt middle
  rw [show t+1+(1+u)=t+2+u by omega] at all
  exact ⟨all,halted_sequence fastCountProgram (returnGate body) c stop⟩

end NLARootBatch
end
