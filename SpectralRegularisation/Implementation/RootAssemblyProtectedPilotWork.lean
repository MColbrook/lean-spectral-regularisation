module

public import SpectralRegularisation.Implementation.RootAssemblyPrivatizeOriginalTraceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPrivateDescent
open Matrix DeterministicSpectralRegularisation NLARootAssemblyPrivateArena NLARootAssemblyChildReceiver
  NLARootAssemblyPrivateEntry NLABalancedRecoveryStageSequence

/-- A literal pilot may inspect the computation while preserving the complete original
input outside its own lane. This permits later independent branch programs to read the same input. -/
theorem protected_pilot {n steps:ℕ} (A:CMatrix n) (δ:ℝ) (code:Program) (raw:MachineState)
    (run:execute code steps (initialState n A δ)=some raw) (halt:Halted code raw):
    let a:=NLALiteralInputCopy.length n
    ∃ ready:MachineState,execute (selectProgram code) (6*a+17+3*steps) (initialState n A δ)=some ready ∧
      Halted (selectProgram code) ready ∧ Sim 0 a (initialState n A δ).memory {raw with pc:=0} {ready with pc:=0} ∧
      ∀ j:Fin 4,j≠0 → Clean j a ready:=by
  intro a
  let s:=initialState n A δ
  obtain ⟨u,eu,hu,s0,banks⟩:=initial_entry n A δ
  obtain ⟨f,ef,hf,sim,hold⟩:=run_private 0 a code s {u with pc:=0} raw steps (by simpa [a] using s0) run halt
  let final:=relocateState entry.length f
  have ex:=execute_sequence entry (instructions 0 0 code) s u f _ _ eu hu ef
  have ticks:6*a+17+3*steps=(6*a+16)+1+3*steps:=by omega
  have virt:Sim 0 a s.memory {raw with pc:=0} {final with pc:=0}:=by
    have changePc:Sim 0 (a+(0:Fin 4).val) u.memory {raw with pc:=0} {final with pc:=0}:={sim with pc:=rfl}
    have prior:Sim 0 a u.memory {raw with pc:=0} {final with pc:=0}:=by simpa only [Fin.val_zero,Nat.add_zero] using changePc
    refine {prior with outside:=?_}
    intro x outside
    exact (prior.outside x outside).trans (s0.outside x outside)
  refine ⟨final,ticks ▸ ex,halted_sequence _ _ _ hf,virt,?_⟩
  intro j ne
  have base:=clean_initial n A δ u s0 banks j ne
  have before:Clean j a {u with pc:=0}:=⟨base.memory,base.indices,base.reals⟩
  have c:Clean j a f:=before.of_holds (hold j ne)
  exact ⟨c.memory,c.indices,c.reals⟩
end NLARootAssemblyPrivateDescent
end
