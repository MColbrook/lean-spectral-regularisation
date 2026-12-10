module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetEmptyRankBanksWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSelectedNearTermWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 23000
namespace NLARootBatch.LocalTarget
open NLARootBatch.MomentGeometry DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence NLANaturalIndexCode
def rankDispatch (positive zero:Program):=sequenceProgram (program widthArgs) (IndexTest.code 193101 191410 positive zero)
theorem rank_dispatch (positive zero:Program)(a:MachineState)(pc:a.pc=0)(t:ℕ)(f:MachineState):
    let M:=max (a.indices 187430) (a.indices 187440)
    let branch:=if 0<M then positive else zero
    let initial:=run widthArgs a
    execute branch t {initial with pc:=0}=some f → Halted branch f →
    ∃u b,execute (rankDispatch positive zero) u a=some b ∧ Halted (rankDispatch positive zero) b ∧
      u≤t+15 ∧ b.memory=f.memory ∧ b.indices=f.indices ∧ b.registers=f.registers:=by
  intro M code initial op halt
  have h:=program_correct widthArgs a pc
  have mx:initial.indices 191410=M:=(local_width_args a).1
  have small:initial.indices 193101=0:=by
    change (run widthArgs a).indices 193101=0
    simp [widthArgs,run,applyAssignment,destination,value]
  let c:MachineState:={initial with pc:=0}
  by_cases pos:0<M
  · have eq:code=positive:=if_pos pos
    rw [eq] at op halt
    obtain ⟨bRun,bHalt⟩:=IndexTest.take_true 193101 191410 positive zero c f t rfl (by change initial.indices 193101 < initial.indices 191410;rw [small,mx];exact pos) op halt
    exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ h.1 h.2.1 bRun,halted_sequence _ _ _ bHalt,by change 11+1+(1+t)≤_;omega,rfl,rfl,rfl⟩
  · have eq:code=zero:=if_neg pos
    rw [eq] at op halt
    obtain ⟨bRun,bHalt⟩:=IndexTest.take_false 193101 191410 positive zero c f t rfl (by change initial.indices 191410 ≤ initial.indices 193101;rw [small,mx];omega) op halt
    exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ h.1 h.2.1 bRun,halted_sequence _ _ _ bHalt,by change 11+1+(1+t)≤_;omega,rfl,rfl,rfl⟩
end NLARootBatch.LocalTarget
end
