module

public import SpectralRegularisation.Implementation.RootRecursiveBasePathWork

@[expose] public section

/-! Placement of a concretely derived kernel chain into the fixed controller.
The trace is an internal compiler premise, instantiated by actual component
execution proofs. It is never an input to the final root-solver theorem.
Every source halt replaced by an ordinary fixed jump is already charged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveChainPlacement
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootRecursiveCoreProgram

theorem placed_chain_execute (radix power j target ticks : ℕ)
    (sources : List Program) (hNonempty : sources≠[])
    (hj : j<(parts radix power).length)
    (hPart : (parts radix power)[j]=chainFragment sources target)
    (initial output : MachineState) (hpc : initial.pc=label radix power j)
    (trace : ChainExecution sources initial ticks output) :
    execute (NLARootRecursiveCoreProgram.coreProgram radix power) ticks initial=
      some {output with pc:=label radix power target} := by
  obtain ⟨before,after,hProgram,hLength⟩:=assemble_fragment (parts radix power) j hj
  rw [hPart] at hProgram
  have hP : NLARootRecursiveCoreProgram.coreProgram radix power=
      before++chainCode sources before.length (label radix power target)++after := by
    simpa only [NLARootRecursiveCoreProgram.coreProgram,chainFragment,←hLength,label] using hProgram
  have hStart : {initial with pc:=before.length}=initial := by
    rw [hLength]
    change {initial with pc:=label radix power j}=initial
    rw [←hpc]
  have h:=chainExecution_compile trace before after (label radix power target)
  rw [hStart] at h
  simpa only [←hP,if_neg hNonempty] using h

end NLARootRecursiveChainPlacement
end
