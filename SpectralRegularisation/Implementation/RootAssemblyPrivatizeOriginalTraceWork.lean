module

public import SpectralRegularisation.Implementation.RootAssemblyLiteralPhysicalChildWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLARootAssemblyPrivateDescent
open Matrix DeterministicSpectralRegularisation NLARootAssemblyPrivateArena NLARootAssemblyChildReceiver
  NLARootAssemblyPrivateEntry NLABalancedRecoveryStageSequence

/-- Any halted literal original-input prefix may be replayed by the existing
fixed lane compiler. All other lanes are still clean and all ordinary fields
of the checked virtual result are present on lane zero. -/
theorem privatize_original_trace {n steps:ℕ} (A:CMatrix n) (δ:ℝ) (code:Program) (raw:MachineState)
    (run:execute code steps (initialState n A δ)=some raw) (halt:Halted code raw):
    let a:=NLALiteralInputCopy.length n
    ∃ (ready:MachineState) (old:ℕ→ℝ),
      execute (selectProgram code) (6*a+17+3*steps) (initialState n A δ)=some ready ∧
      Halted (selectProgram code) ready ∧ Sim 0 a old {raw with pc:=0} {ready with pc:=0} ∧
      ∀ j:Fin 4,j≠0 → Clean j a ready :=by
  intro a
  let input:=initialState n A δ
  obtain ⟨u,eu,hu,s0,bank0⟩:=initial_entry n A δ
  obtain ⟨v,ev,hv,sv,preserve⟩:=run_private 0 a code input {u with pc:=0} raw steps (by simpa [a] using s0) run halt
  let ready:=relocateState entry.length v
  have joint:=execute_sequence entry (instructions 0 0 code) input u v _ _ eu hu ev
  have complete:execute (selectProgram code) (6*a+17+3*steps) input=some ready:=by
    rw [show 6*a+17+3*steps=(6*a+16)+1+3*steps by omega]
    exact joint
  have reset:Sim 0 (a+(0:Fin 4).val) u.memory {raw with pc:=0} {ready with pc:=0}:={sv with pc:=rfl}
  refine ⟨ready,u.memory,complete,halted_sequence _ _ _ hv,by simpa only [Fin.val_zero,Nat.add_zero] using reset,?_⟩
  intro j ne
  have previous:=clean_initial n A δ u s0 bank0 j ne
  have frame:=preserve j ne
  have clean:Clean j a v:=previous.of_holds ⟨frame.memory,frame.indices,frame.reals⟩
  exact ⟨clean.memory,clean.indices,clean.reals⟩
end NLARootAssemblyPrivateDescent
end
