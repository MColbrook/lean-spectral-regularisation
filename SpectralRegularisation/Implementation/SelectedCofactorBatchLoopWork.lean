module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchStepWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchReturnWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchLoop
open DeterministicSpectralRegularisation
open NLASelectedCofactorBatchProgram NLASelectedCofactorBatchCalls
open NLASelectedCofactorBatchInvariant NLASelectedCofactorBatchReturn

theorem loop_execute (column : Bool) (k count table output remaining : ℕ)
    (original : MachineState) (hSep : table+2*count*k*k≤output) :
    ∀(node : ℕ)(s : MachineState),node+remaining=count → s.pc=address column 2 →
      Invariant column k count table output node original s →
      ∃ticks final,execute (batchProgram column) ticks s=some final ∧
        final.pc=address column 9 ∧
        Invariant column k count table output count original final ∧
        Returned k count output final ∧ ticks≤remaining*roundClock k+9 := by
  induction remaining with
  | zero =>
      intro node s hEnd hp h
      have hn : node=count := by omega
      subst node
      obtain ⟨final,he,hpc,hInv,hReturned⟩:=
        return_execute column k count table output original s hp h
      exact ⟨9,final,he,hpc,hInv,hReturned,by simp⟩
  | succ remaining ih =>
      intro node s hEnd hp h
      have hn : node<count := by omega
      obtain ⟨ts,t,hs,hpt,hInvT,ht⟩:=
        NLASelectedCofactorBatchStep.step_execute column k count table output node
          original s hp h hn hSep
      obtain ⟨tu,u,hu,hpu,hInvU,hReturned,hb⟩:=
        ih (node+1) t (by omega) hpt hInvT
      refine ⟨ts+tu,u,?_,hpu,hInvU,hReturned,?_⟩
      · rw [execute_add,hs,Option.bind_some]
        exact hu
      · calc
          ts+tu≤roundClock k+(remaining*roundClock k+9) := Nat.add_le_add ht hb
          _=(remaining+1)*roundClock k+9 := by ring

end NLASelectedCofactorBatchLoop
