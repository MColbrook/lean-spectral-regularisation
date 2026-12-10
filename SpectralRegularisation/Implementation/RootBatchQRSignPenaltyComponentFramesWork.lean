module

public import SpectralRegularisation.Implementation.RootBatchQRSignPenaltyReadSetupWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPenaltyTablePortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Packed NLARealRegisterFrames
def proxyCloseArgs (imag:Bool):List Assignment:=[.add 31 (colSlot imag) 130800]
def proxyClose (imag:Bool):=program (proxyCloseArgs imag)
theorem close_proxy_component (imag:Bool) (a:MachineState) (pc:a.pc=0):
    let f:=run (proxyCloseArgs imag) a
    execute (proxyClose imag) 1 a=some f ∧ Halted (proxyClose imag) f ∧ f.indices 31=a.indices (colSlot imag)+a.indices 130800 ∧
      f.memory=a.memory ∧ f.registers=a.registers ∧ ∀ k,k≠31 → f.indices k=a.indices k:=by
  intro f;obtain ⟨e,h,_⟩:=program_correct (proxyCloseArgs imag) a pc
  exact ⟨e,h,by simp [f,proxyCloseArgs,run,applyAssignment,destination,value],run_memory _ _,run_reals _ _,
    fun k ne=>by simp [f,proxyCloseArgs,run,applyAssignment,destination,Function.update_of_ne ne]⟩
theorem proxy_setup_index_frame (imag:Bool) {a f:MachineState} {t:ℕ} (ex:execute (proxyReadSetup imag) t a=some f) (k:ℕ)
    (inport:k∈partControlIndices) (nc:k≠colSlot imag) (nb:k≠biasSlot imag):f.indices k=a.indices k:=by
  apply execute_keeps_index _ _ _ _ _ _ ex
  simp only [partControlIndices,List.mem_cons,List.not_mem_nil,or_false] at inport
  rcases inport with h|h|h|h|h|h|h|h|h|h <;> subst k <;> cases imag <;> first | contradiction | (unfold programKeepsIndex;decide +kernel)
theorem proxy_setup_real_frame (imag:Bool) {a f:MachineState} {t:ℕ} (ex:execute (proxyReadSetup imag) t a=some f) (k:ℕ) (hk:k∈partControlReals):
    f.registers k=a.registers k:=by
  apply execute_keeps_real _ _ _ _ _ _ ex
  simp only [partControlReals,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h <;> subst k <;> cases imag <;> unfold programKeepsReal <;> decide +kernel
end NLARootBatch.Proxy
end
