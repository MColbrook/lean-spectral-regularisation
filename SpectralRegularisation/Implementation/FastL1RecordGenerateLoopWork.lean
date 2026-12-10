module

public import SpectralRegularisation.Implementation.FastL1RecordGenerateDataWork

@[expose] public section

/-! Full executed generation loop. The original source and Nat-cast
label sequence are preserved while every read/write/guard is charged. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordGenerateLoop
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1RecordGenerateMachine NLAFastL1RecordGenerateMath NLAFastL1RecordGenerateData

theorem generation_suffix_correct (remaining : ℕ) (xOrder : Bool) (n source destination j : ℕ)
    (sx sy : ℝ) (original : ℕ → ℝ) (s : MachineState) (hTotal : j+remaining=n)
    (hp : s.pc=9) (h : Data n source destination j sx sy original s)
    (hSep : destination+3*n ≤ source ∨ source+2*n ≤ destination) :
    ∃ ticks final,execute (generateProgram xOrder) ticks s=some final ∧ Halted (generateProgram xOrder) final ∧
      Data n source destination n sx sy original final ∧
      final.memory=writeRows s.memory (destination+3*j) (rowsFrom xOrder original source sx sy j remaining) ∧
      ticks ≤ 18*remaining+1 := by
  induction remaining generalizing j s with
  | zero =>
    have hEq : j=n:=by omega
    subst j
    have hStop : ¬s.indices 114803<s.indices 114800:=by rw [h.position,h.count];omega
    refine ⟨1,{s with pc:=27},guard_false xOrder s hp hStop,halted xOrder _ rfl,data_pc h 27,?_,by omega⟩
    rfl
  | succ remaining ih =>
    have hj : j<n:=by omega
    have hGuard : s.indices 114803<s.indices 114800:=by rw [h.position,h.count];exact hj
    have hBody : execute (generateProgram xOrder) 17 {s with pc:=10}=some (rowState xOrder s):=
      body_execute xOrder _ rfl h.one h.two h.three h.real_one
    have hStep : execute (generateProgram xOrder) 18 s=some (rowState xOrder s):=by
      rw [show 18=1+17 by omega,execute_add,guard_true xOrder s hp hGuard,Option.bind_some]
      exact hBody
    have hNext:=step_data xOrder n source destination j sx sy original s h hj hSep
    obtain ⟨tr,final,hRest,hHalt,hData,hMemory,ht⟩:=
      ih (j+1) (rowState xOrder s) (by omega) rfl hNext
    have hOne:=step_memory xOrder n source destination j sx sy original s h hj
    have hAddress : destination+3*(j+1)=destination+3*j+3:=by omega
    rw [hOne,hAddress] at hMemory
    refine ⟨18+tr,final,?_,hHalt,hData,?_,by omega⟩
    · rw [execute_add,hStep,Option.bind_some]
      exact hRest
    · change final.memory=writeRows s.memory (destination+3*j)
        (makeRecord xOrder original source sx sy j::rowsFrom xOrder original source sx sy (j+1) remaining)
      rw [writeRows_cons]
      exact hMemory

end NLAFastL1RecordGenerateLoop
end
