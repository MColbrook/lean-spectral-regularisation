module

public import SpectralRegularisation.Implementation.BalancedRecoveryDepthDataWork

@[expose] public section

/-! The actual shared ceil-log kernel inside each of the three fixed call
sites. These are derived local traces, not future-trace assumptions. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryDepthCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABalancedRecoveryDepthProgram NLABalancedRecoveryDepthData

def indexScratch : List ℕ := [100,102,103,104,105,32001,32011,32012,32013,32014,32015,32016,32017,32018,32019]

theorem prepared_memory (j : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared j args s).memory=s.memory := run_memory args {s with pc:=0}

theorem prepared_reals (j : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared j args s).registers=s.registers := run_reals args {s with pc:=0}

theorem prepared_index_frame (j : ℕ) (args : List Assignment) (s : MachineState)
    (hDest : ∀ a∈args,destination a∈indexScratch) (r : ℕ) (hOutside : r∉indexScratch) :
    (prepared j args s).indices r=s.indices r := by
  apply run_index_outside args {s with pc:=0} r
  intro a ha hEq
  apply hOutside
  rw [hEq]
  exact hDest a ha

theorem ceil_call (j Q m b source B : ℕ) (hj : j<7)
    (hBlock : block j=call j NLANaturalCeilLog.ceilLogProgram)
    (s : MachineState) (hpc : s.pc=address j) (hQ : s.indices 105=Q)
    (hCache : Cache m b source B s) :
    ∃ final,execute depthProgram (3*Nat.clog 2 Q+6) s=some final ∧
      final.pc=address (j+1) ∧ Cache m b source B final ∧
      final.indices 100=Nat.clog 2 Q ∧ final.indices 103=2^(final.indices 100) ∧
      final.indices 105=Q ∧ final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ r,r≠100 → r≠102 → r≠103 → r≠104 → final.indices r=s.indices r) := by
  obtain ⟨u,hRun,hHalt,hEnd,hLog,hPower,hBound,hPos,hUpper,hLeast,hInput,hMem,hReal,hIdx⟩:=
    NLANaturalCeilLog.ceilLogProgram_correct Q {s with pc:=0} rfl hQ
  have hCall:=execute_call j _ hj hBlock s u hpc (3*Nat.clog 2 Q+5) hRun hHalt
  have hFinalCache : Cache m b source B (returned j u) := by
    apply hCache.transfer
    intro r hr _ _ _ _ _
    exact hIdx r (by omega) (by omega) (by omega) (by omega)
  refine ⟨returned j u,?_,rfl,hFinalCache,hLog,hPower,hInput,hMem,hReal,hIdx⟩
  simpa only [Nat.add_assoc] using hCall

end NLABalancedRecoveryDepthCalls
end
