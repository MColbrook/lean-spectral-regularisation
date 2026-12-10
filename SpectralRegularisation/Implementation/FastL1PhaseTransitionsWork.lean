module

public import SpectralRegularisation.Implementation.FastL1PhaseDataWork

@[expose] public section

/-! Every phase marshaling and return instruction is executed. There is
no free decoder, reflection sign, metadata assignment or call overhead. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1PhaseTransitions
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1GeneratedPointMath
  NLAFastL1PhaseProgram NLAFastL1PhaseData

def signState (a b : Bool) (s : MachineState) : MachineState:=
  {s with
    pc:=2
    registers:=Function.update (Function.update s.registers 20 (reflectionSign a)) 21 (reflectionSign b)}
def headerState (a b : Bool) (s : MachineState) : MachineState:=run genArgs (signState a b s)

theorem code_block_execute (p before after : Program) (assignments : List Assignment) (s : MachineState)
    (hProgram : p=before++code assignments before.length++after) (hp : s.pc=before.length) :
    execute p assignments.length s=some (run assignments s):=by
  rw [hProgram]
  exact code_execute assignments before after s hp

theorem header_execute (a b : Bool) (s : MachineState) (hp : s.pc=0) :
    execute (phaseProgram a b) 5 s=some (headerState a b s):=by
  have hSigns : execute (phaseProgram a b) 2 s=some (signState a b s):=by
    cases a <;> cases b <;>
      simp [execute,step,phaseProgram,beforeSweep,beforeSortX,beforeGenX,beforeCtor,beforeSortY,
        phaseHeader,hp,signState,reflectionSign]
  let before : Program:=[.literal 20 (if a then -1 else 1) 1,.literal 21 (if b then -1 else 1) 2]
  have hProgram : phaseProgram a b=before++code genArgs before.length++genYCode++afterGenY:=by
    simp [phaseProgram,beforeSweep,beforeSortX,beforeGenX,beforeCtor,beforeSortY,phaseHeader,before,afterGenY,List.append_assoc]
  have hArgs : execute (phaseProgram a b) 3 (signState a b s)=some (headerState a b s):=by
    have h:=code_block_execute (phaseProgram a b) before (genYCode++afterGenY) genArgs (signState a b s)
      (by simpa only [List.append_assoc] using hProgram) rfl
    simpa only [headerState,genArgs,List.length_cons,List.length_nil] using h
  rw [show 5=2+3 by omega,execute_add,hSigns,Option.bind_some]
  exact hArgs

theorem header_values (a b : Bool) (n source output D : ℕ) (s : MachineState)
    (h : Params n source output D s) :
    Params n source output D (headerState a b s) ∧
      (headerState a b s).indices 114800=n ∧ (headerState a b s).indices 114801=source ∧
      (headerState a b s).indices 114802=output+n ∧
      (headerState a b s).registers 20=reflectionSign a ∧ (headerState a b s).registers 21=reflectionSign b ∧
      (headerState a b s).pc=5 ∧ ScratchFrame n output s (headerState a b s) := by
  have hSignParams : Params n source output D (signState a b s):={h with}
  have hArgsFrame:=args_frame genArgs (Or.inl rfl) n output (signState a b s)
  have hValues:=gen_args_values n source output D (signState a b s) hSignParams
  have hSignFrame : ScratchFrame n output s (signState a b s):=by
    refine ⟨fun _ _=>rfl,fun _ _=>rfl,?_⟩
    intro r hr
    simp [signState,Function.update_of_ne (show r≠20 by omega),Function.update_of_ne (show r≠21 by omega)]
  refine ⟨params_frame hSignParams hArgsFrame.indices,hValues.1,hValues.2.1,hValues.2.2,?_,?_,?_,
    scratch_trans hSignFrame hArgsFrame⟩
  · simp [headerState,run_reals,signState]
  · simp [headerState,run_reals,signState]
  · simp [headerState,run_pc,genArgs,signState]

theorem sortY_args_execute (a b : Bool) (s : MachineState) (hp : s.pc=33) :
    execute (phaseProgram a b) 3 s=some (run sortArgs s) := by
  let before:=phaseHeader a b++genYCode
  have hL : before.length=33:=by simp [before,header_length,genY_length]
  have hProgram : phaseProgram a b=before++code sortArgs before.length++(sortYCode++afterSortY):=by
    simp [phaseProgram,beforeSweep,beforeSortX,beforeGenX,beforeCtor,beforeSortY,before,hL,afterSortY,List.append_assoc]
  have h:=code_block_execute (phaseProgram a b) before (sortYCode++afterSortY) sortArgs s hProgram (by simpa only [hL] using hp)
  simpa only [sortArgs,List.length_cons,List.length_nil] using h

theorem ctor_args_execute (a b : Bool) (s : MachineState) (hp : s.pc=115) :
    execute (phaseProgram a b) 4 s=some (run ctorArgs s) := by
  let before:=beforeSortY a b++sortYCode
  have hL : before.length=115:=by simp [before,beforeSortY_length,sortY_length]
  have hProgram : phaseProgram a b=before++code ctorArgs before.length++(ctorCode++afterCtor):=by
    simp [phaseProgram,beforeSweep,beforeSortX,beforeGenX,beforeCtor,before,hL,afterCtor,List.append_assoc]
  have h:=code_block_execute (phaseProgram a b) before (ctorCode++afterCtor) ctorArgs s hProgram (by simpa only [hL] using hp)
  simpa only [ctorArgs,List.length_cons,List.length_nil] using h

theorem genX_args_execute (a b : Bool) (s : MachineState) (hp : s.pc=210) :
    execute (phaseProgram a b) 3 s=some (run genArgs s) := by
  let before:=beforeCtor a b++ctorCode
  have hL : before.length=210:=by simp [before,beforeCtor_length,ctor_length]
  have hProgram : phaseProgram a b=before++code genArgs before.length++(genXCode++afterGenX):=by
    simp [phaseProgram,beforeSweep,beforeSortX,beforeGenX,before,hL,afterGenX,List.append_assoc]
  have h:=code_block_execute (phaseProgram a b) before (genXCode++afterGenX) genArgs s hProgram (by simpa only [hL] using hp)
  simpa only [headerState,genArgs,List.length_cons,List.length_nil] using h

theorem sortX_args_execute (a b : Bool) (s : MachineState) (hp : s.pc=241) :
    execute (phaseProgram a b) 3 s=some (run sortArgs s) := by
  let before:=beforeGenX a b++genXCode
  have hL : before.length=241:=by simp [before,beforeGenX_length,genX_length]
  have hProgram : phaseProgram a b=before++code sortArgs before.length++(sortXCode++afterSortX):=by
    simp [phaseProgram,beforeSweep,beforeSortX,before,hL,afterSortX,List.append_assoc]
  have h:=code_block_execute (phaseProgram a b) before (sortXCode++afterSortX) sortArgs s hProgram (by simpa only [hL] using hp)
  simpa only [sortArgs,List.length_cons,List.length_nil] using h

theorem sweep_args_execute (a b : Bool) (s : MachineState) (hp : s.pc=323) :
    execute (phaseProgram a b) 7 s=some (run sweepArgs s) := by
  let before:=beforeSortX a b++sortXCode
  have hL : before.length=323:=by simp [before,beforeSortX_length,sortX_length]
  have hProgram : phaseProgram a b=before++code sweepArgs before.length++(sweepCode++([.halt] : Program)):=by
    simp [phaseProgram,beforeSweep,before,hL,List.append_assoc]
  have h:=code_block_execute (phaseProgram a b) before (sweepCode++([.halt] : Program)) sweepArgs s hProgram (by simpa only [hL] using hp)
  simpa only [sweepArgs,List.length_cons,List.length_nil] using h

end NLAFastL1PhaseTransitions
end
