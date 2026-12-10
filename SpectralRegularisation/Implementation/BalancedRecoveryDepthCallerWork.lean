module

public import SpectralRegularisation.Implementation.BalancedRecoveryDepthExecutionWork

@[expose] public section

/-! Fetched-stop caller for the ordinary coefficient-bit-to-depth routine.
All precision values are inherited from its actual computed result. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryDepthCaller
open DeterministicSpectralRegularisation NLABalancedRecoveryDepthProgram
open NLABalancedRecoveryDepthData NLABalancedRecoveryDepthCalls NLABalancedRecoveryDepthExecution

theorem depthProgram_in_caller (before after : Program) (stop : Instruction)
    (m b source B : ℕ) (s : MachineState) (hpc : s.pc=before.length)
    (hM : s.indices 32000=m) (hBits : s.indices 32010=b)
    (hSource : s.indices 32002=source) (hB : s.indices 32003=B) :
    let bits:=b+40*m+40+Nat.clog 2 (m+1)
    let Q:=m+8388608*m*(bits+Nat.clog 2 (2*m)+1)
    ∃ final,execute (embedProgram before depthProgram after stop)
        (3*Nat.clog 2 (m+1)+3*Nat.clog 2 (2*m)+3*Nat.clog 2 Q+42) s=some final ∧
      (embedProgram before depthProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address 7 ∧ Cache m b source B final ∧
      final.indices 32019=bits ∧ final.indices 32001=Nat.clog 2 Q ∧
      final.indices 32012=2^(final.indices 32001) ∧ Q≤final.indices 32012 ∧
      0<final.indices 32012 ∧ final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ r,r∉indexScratch → final.indices r=s.indices r) := by
  dsimp only
  obtain ⟨result,hRun,hHalt,hEnd,hCache,hComputedBits,hK,hN,hBound,hPos,hMem,hReal,hIndex⟩:=
    depthProgram_correct m b source B {s with pc:=0} rfl hM hBits hSource hB
  have hStart : relocateState before.length {s with pc:=0}=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute before depthProgram after stop _ {s with pc:=0} result hRun
  rw [hStart] at hTrace
  exact ⟨relocateState before.length result,hTrace,
    embedProgram_halt_target before _ after stop result hHalt,
    congrArg (before.length+·) hEnd,hCache.transfer (fun _ _ _ _ _ _ _=>rfl),
    hComputedBits,hK,hN,hBound,hPos,hMem,hReal,hIndex⟩

end NLABalancedRecoveryDepthCaller
end
