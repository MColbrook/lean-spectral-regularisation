module

public import SpectralRegularisation.Implementation.RootGeneralGeneratorPackLayoutWork

@[expose] public section

/-! Starting from the transform's address book, compute every new physical
address using the thirteen index instructions and the intervening transfer. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct

def setupProgram : Program := sequenceProgram (NLANaturalIndexCode.program thinCode) (NLANaturalIndexCode.program packCode)

theorem setup {g : Layout} (s : MachineState) (pc : s.pc=0) (b : Book g s) :
    ∃ f, execute setupProgram 14 s=some f ∧ Halted setupProgram f ∧ PackBook g f ∧ f.memory=s.memory ∧
      (∀ i,129000 ≤ i → f.indices i=s.indices i) ∧ f.registers=s.registers := by
  let a:=run thinCode s
  let a0:={a with pc:=0}
  let c:=run packCode a0
  let f:=relocateState (NLANaturalIndexCode.program thinCode).length c
  obtain ⟨ea,ha,_⟩:=NLANaturalIndexCode.program_correct thinCode s pc
  obtain ⟨ec,hc,_⟩:=NLANaturalIndexCode.program_correct packCode a0 rfl
  have thin : ThinBook g a0 := (thin_args_ready s b).transfer (fun _ _=>rfl)
  have pack : PackBook g c:=pack_layout thin
  have frame (prog : List Assignment) (t : MachineState) (bound : ∀ j ∈ prog,destination j < 129000)
      (i : ℕ) (hi : 129000 ≤ i) : (run prog t).indices i=t.indices i := by
    apply run_index_outside
    intro j hj
    have := bound j hj
    omega
  have ex:=execute_sequence _ _ s a c 6 7 ea ha ec
  refine ⟨f,ex,halted_sequence _ _ _ hc,pack.transfer (fun _ _=>rfl),
    (run_memory packCode a0).trans (run_memory thinCode s),?_ ,(run_reals packCode a0).trans (run_reals thinCode s)⟩
  intro i hi
  exact (frame packCode a0 (by decide) i hi).trans (frame thinCode s (by decide) i hi)

end NLARootGeneralGenerator
end
