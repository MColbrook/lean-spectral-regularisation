module

public import SpectralRegularisation.Implementation.MemoryBaseCompilerStepWork

@[expose] public section

/-! Exact full execution and halt transfer for the memory-base compiler.
The complete old physical prefix is retained at every source run length. -/
noncomputable section
set_option autoImplicit false
namespace NLAMemoryBaseCompiler
open DeterministicSpectralRegularisation

theorem execute_compile {base scratch B ticks : ℕ} {p : Program}
    (hFresh : Fresh base scratch p) {logical physical logicalFinal : MachineState}
    (hRel : StateRel base scratch B logical physical)
    (he : execute p ticks logical=some logicalFinal) :
    ∃ physicalFinal,execute (compile base scratch p) (2*ticks) physical=some physicalFinal ∧
      StateRel base scratch B logicalFinal physicalFinal ∧
      (∀ address,address<B → physicalFinal.memory address=physical.memory address) := by
  induction ticks generalizing logical physical logicalFinal with
  | zero =>
    simp only [execute,Option.some.injEq] at he
    subst logicalFinal
    exact ⟨physical,rfl,hRel,fun _ _=>rfl⟩
  | succ ticks ih =>
    cases hStep : step p logical with
    | none => simp [execute,hStep] at he
    | some middle =>
      have hRest : execute p ticks middle=some logicalFinal := by
        simpa [execute,hStep] using he
      cases hFetch : p[logical.pc]? with
      | none => simp [step,hFetch] at hStep
      | some instruction =>
        obtain ⟨physicalMiddle,heStep,hMiddle,hPrefix⟩:=step_compile hFresh hRel instruction hFetch hStep
        obtain ⟨physicalFinal,heRest,hFinal,hFrame⟩:=ih hMiddle hRest
        have hAll:=NLAScalarTrialSelector.execute_trans (compile base scratch p) 2 (2*ticks)
          physical physicalMiddle physicalFinal heStep heRest
        refine ⟨physicalFinal,?_,hFinal,fun address ha=>(hFrame address ha).trans (hPrefix address ha)⟩
        simpa only [show 2+2*ticks=2*(ticks+1) by omega] using hAll

theorem halted_compile {base scratch B : ℕ} {p : Program}
    {logical physical : MachineState} (hRel : StateRel base scratch B logical physical)
    (hh : Halted p logical) : Halted (compile base scratch p) physical := by
  have hFetch:=compile_fetch base scratch p logical.pc 0 .halt hh (by decide)
  unfold Halted
  rw [hRel.pc]
  simpa only [Nat.add_zero,block,List.getElem?_cons_zero] using hFetch

end NLAMemoryBaseCompiler
end
