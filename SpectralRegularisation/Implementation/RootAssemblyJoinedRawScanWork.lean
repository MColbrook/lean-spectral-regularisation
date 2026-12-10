module

public import SpectralRegularisation.Implementation.RootAssemblyPrivatizeOriginalTraceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPrivateDescent
open Matrix DeterministicSpectralRegularisation NLARootAssemblyPrivateArena NLABalancedRecoveryStageSequence

/-- Generic prefix and relocated scanner composition, with all expensive
programs still variables when the concatenation equations are kernel checked. -/
theorem join_observed_prefix_full_state (pre tail:Program) {n:ℕ} (A:CMatrix n) (δ:ℝ) (t v shift:ℕ) (b s:MachineState)
    (first:execute pre t (initialState n A δ)=some b) (ph:Halted pre b)
    (scan:execute tail v {b with pc:=0}=some (relocateState shift s)) (sh:Halted tail (relocateState shift s)):
    let code:=sequenceProgram pre tail
    let time:=t+1+v
    ∃ (raw phys:MachineState) (old:ℕ→ℝ),execute code time (initialState n A δ)=some raw ∧ Halted code raw ∧
      ({raw with pc:=0}:MachineState)={s with pc:=0} ∧
      execute (selectProgram code) (6*NLALiteralInputCopy.length n+17+3*time) (initialState n A δ)=some phys ∧
      Halted (selectProgram code) phys ∧ Sim 0 (NLALiteralInputCopy.length n) old {s with pc:=0} {phys with pc:=0} ∧
      Clean 1 (NLALiteralInputCopy.length n) phys:=by
  intro code time
  let raw:=relocateState pre.length (relocateState shift s)
  have ex:execute code time (initialState n A δ)=some raw:=execute_sequence pre tail _ b _ t v first ph scan
  have hh:Halted code raw:=halted_sequence pre tail _ sh
  obtain ⟨phys,old,ep,hp,sim,fresh⟩:=privatize_original_trace A δ code raw ex hh
  exact ⟨raw,phys,old,ex,hh,rfl,ep,hp,sim,fresh 1 (by decide)⟩
end NLARootAssemblyPrivateDescent
end
