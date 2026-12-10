module

public import SpectralRegularisation.Implementation.RootBatchWidenSideAllocationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation NLANaturalIndexCode
def momentPorts:List Assignment:=[.literal 4 0,.literal 5 1,.add 0 187515 4,.add 1 187500 5,.add 15 187536 4,.add 16 187537 4,.add 140015 187538 4,.add 140016 187539 4]
theorem moment_ports (a:MachineState)(pc:a.pc=0):let f:=run momentPorts a
    execute (program momentPorts) 8 a=some f ∧ Halted (program momentPorts) f ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
    f.indices 0=a.indices 187515 ∧ f.indices 1=a.indices 187500+1 ∧ f.indices 15=a.indices 187536 ∧ f.indices 16=a.indices 187537 ∧
    f.indices 140015=a.indices 187538 ∧ f.indices 140016=a.indices 187539 ∧ ∀ k,k∉momentPorts.map destination → f.indices k=a.indices k:=by
  intro f;obtain ⟨ex,hh,_⟩:=program_correct momentPorts a pc
  refine ⟨ex,hh,run_memory _ _,run_reals _ _,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try solve | simp [f,momentPorts,run,applyAssignment,destination,value]
  intro k hk;apply run_index_outside momentPorts a k;intro w hw eq
  exact hk (List.mem_map.mpr ⟨w,hw,eq.symm⟩)
end NLARootBatch.MomentEmbed
end
