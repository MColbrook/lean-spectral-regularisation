module

public import SpectralRegularisation.Implementation.FastL1TopTwoQueryMachineWork

@[expose] public section

/-! Actual constant-work exclusion query, with every branch and address
calculation charged. The worst case uses eighteen ordinary instructions. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TopTwoQueryRuntime
open DeterministicSpectralRegularisation NLAFastL1TopTwoQueryMachine

def firstContext (s : MachineState) : MachineState:=firstState {flagState s with pc:=6}

def secondContext (s : MachineState) : MachineState:=secondState {firstContext s with pc:=12}

def queryOutput (s : MachineState) : MachineState :=
  if (flagState s).registers 8<(flagState s).registers 0 then
    if (firstContext s).registers 7=(firstContext s).registers 2 then
      if (secondContext s).registers 8<(secondContext s).registers 3 then secondValue (secondContext s)
      else emptyValue (secondContext s)
    else firstValue (firstContext s)
  else emptyValue (flagState s)

theorem output_pc (s : MachineState) : (queryOutput s).pc=21 := by
  unfold queryOutput
  split_ifs <;> rfl

theorem query_execute (s : MachineState) (hp : s.pc=0) :
    ∃ ticks,execute queryProgram ticks s=some (queryOutput s) ∧
      Halted queryProgram (queryOutput s) ∧ ticks ≤ 18 := by
  have hSetup:=setup_execute s hp
  have hOne : (flagState s).indices 114427=1:=by simp [flagState]
  by_cases h0 : (flagState s).registers 8<(flagState s).registers 0
  · have hFlag:=flag_present_execute (flagState s) rfl h0
    have hFirst : execute queryProgram 4 {flagState s with pc:=6}=some (firstContext s):=
      first_execute _ rfl hOne
    by_cases hEq : (firstContext s).registers 7=(firstContext s).registers 2
    · have hSame:=same_label_execute (firstContext s) rfl hEq
      have hOneFirst : (firstContext s).indices 114427=1:=by
        simp [firstContext,firstState,flagState]
      have hSecond : execute queryProgram 2 {firstContext s with pc:=12}=some (secondContext s):=
        second_execute _ rfl hOneFirst
      by_cases h2 : (secondContext s).registers 8<(secondContext s).registers 3
      · have hOneSecond : (secondContext s).indices 114427=1:=by
          simp [secondContext,secondState,firstContext,firstState,flagState]
        have hValue:=second_value_execute (secondContext s) rfl h2 hOneSecond
        refine ⟨18,?_,halted _ (output_pc s),by decide⟩
        rw [show (18:ℕ)=5+(1+(4+(2+(2+4)))) by decide,
          execute_add,hSetup,Option.bind_some,execute_add,hFlag,Option.bind_some,
          execute_add,hFirst,Option.bind_some,execute_add,hSame,Option.bind_some,
          execute_add,hSecond,Option.bind_some]
        simpa only [queryOutput,if_pos h0,if_pos hEq,if_pos h2] using hValue
      · have hValue:=second_empty_execute (secondContext s) rfl h2
        refine ⟨16,?_,halted _ (output_pc s),by decide⟩
        rw [show (16:ℕ)=5+(1+(4+(2+(2+2)))) by decide,
          execute_add,hSetup,Option.bind_some,execute_add,hFlag,Option.bind_some,
          execute_add,hFirst,Option.bind_some,execute_add,hSame,Option.bind_some,
          execute_add,hSecond,Option.bind_some]
        simpa only [queryOutput,if_pos h0,if_pos hEq,if_neg h2] using hValue
    · obtain ⟨t,hDifferent,ht⟩:=different_label_execute (firstContext s) rfl hEq
      have hValue:=first_value_execute {firstContext s with pc:=15} rfl
      refine ⟨5+1+4+t+2,?_,halted _ (output_pc s),by omega⟩
      rw [show 5+1+4+t+2=5+(1+(4+(t+2))) by omega,
        execute_add,hSetup,Option.bind_some,execute_add,hFlag,Option.bind_some,
        execute_add,hFirst,Option.bind_some,execute_add,hDifferent,Option.bind_some]
      simpa only [queryOutput,if_pos h0,if_neg hEq,firstValue] using hValue
  · have hValue:=flag_empty_execute (flagState s) rfl h0
    refine ⟨7,?_,halted _ (output_pc s),by decide⟩
    rw [show (7:ℕ)=5+2 by decide,execute_add,hSetup,Option.bind_some]
    simpa only [queryOutput,if_neg h0] using hValue

end NLAFastL1TopTwoQueryRuntime
end
