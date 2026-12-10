module

public import SpectralRegularisation.Implementation.FastL1PhaseTransitionsWork
public import SpectralRegularisation.Implementation.FastL1PhaseFramesWork

@[expose] public section

/-! The phase physically produces its full static tree and empty dynamic
cells from the just-sorted ordinary record words. No tree oracle occurs. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1PhaseConstructorStage
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1TopTwoCellData NLAFastL1TreeParentLoopData NLAFastL1PhysicalComponentCaller
  NLAFastL1PhaseProgram NLAFastL1PhaseData NLAFastL1PhaseTransitions NLAFastL1PhaseFrames

theorem construct_stage (a b : Bool) (n source output D : ℕ) (ys : List Record)
    (s : MachineState) (hp : s.pc=115) (hParams : Params n source output D s)
    (hLength : ys.length=n) (hSize : n ≤ 2^D) (hPower : 2^D ≤ 2*n)
    (hRead : ReadsRows s.memory (s.indices 114352) ys)
    (hPointer : s.indices 114352=output+n ∨ s.indices 114352=output+4*n) :
    ∃ ticks final,execute (phaseProgram a b) ticks s=some final ∧ final.pc=210 ∧
      Params n source output D final ∧ Boundaries (2^D) ys (output+7*n) 0 final.memory ∧
      (∀ (f : ℕ → ℝ) i,i<2*2^D-1 → Cell final.memory (output+7*n+9*i) f none none) ∧
      ScratchFrame n output s final ∧ final.registers 20=s.registers 20 ∧ final.registers 21=s.registers 21 ∧
      ticks ≤ 100*2^D+14*n+51 := by
  let ready:=run ctorArgs s
  have hAF:=args_frame ctorArgs (Or.inr (Or.inr (Or.inl rfl))) n output s
  have hArgs:=ctor_args_execute a b s hp
  have hCtorParams:=ctor_args_values n source output D s hParams
  have hPC : ready.pc=(beforeCtor a b).length:=by simp [ready,run_pc,ctorArgs,hp,beforeCtor_length]
  have hStored : ReadsRows ready.memory (s.indices 114352) ys:=by simpa only [ready,run_memory] using hRead
  have hSep : output+7*n+9*(2*2^D-1) ≤ s.indices 114352 ∨ s.indices 114352+3*ys.length ≤ output+7*n:=by
    rw [hLength]
    rcases hPointer with hPointer|hPointer <;> rw [hPointer] <;> omega
  obtain ⟨t,result,hConstructor,hFetch,hParamsF,hReadF,hBound,hEmpty,hOutside,hI,hR,ht⟩:=
    constructor_in_caller (beforeCtor a b) afterCtor (.copy 0 0 210) ys (2^D) (s.indices 114352) (output+7*n)
      ready hPC (by simpa only [hLength] using hCtorParams) (by simpa only [hLength] using hSize) hStored hSep
  rw [←ctor_embed a b] at hConstructor hFetch
  have hReturn:=return_execute a b 210 result hFetch
  let final : MachineState:={result with pc:=210}
  have hCF : ScratchFrame n output ready final:=constructor_frame n output D ready final hPower hOutside hI hR
  have hFrame : ScratchFrame n output s final:=scratch_trans hAF hCF
  refine ⟨4+t+1,final,?_,rfl,params_frame hParams hFrame.indices,hBound,hEmpty,hFrame,?_,?_,?_⟩
  · rw [show 4+t+1=4+(t+1) by omega,execute_add,hArgs,Option.bind_some,execute_add,hConstructor,Option.bind_some]
    exact hReturn
  · exact (hR 20 (by omega)).trans (congrFun (run_reals ctorArgs s) 20)
  · exact (hR 21 (by omega)).trans (congrFun (run_reals ctorArgs s) 21)
  · rw [hLength] at ht;omega

end NLAFastL1PhaseConstructorStage
end
