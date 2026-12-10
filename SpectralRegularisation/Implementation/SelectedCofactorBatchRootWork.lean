module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchLoopWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchPrefixWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchContractWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchRoot
open DeterministicSpectralRegularisation
open NLASelectedCofactorBatchProgram NLASelectedCofactorBatchCalls
open NLASelectedCofactorBatchInvariant NLASelectedCofactorBatchContract

theorem batchProgram_correct (column : Bool) (k count table output : ℕ)
    (s : MachineState) (hp : s.pc=0)
    (hk : s.indices 56000=k) (hc : s.indices 56001=count)
    (ht : s.indices 56002=table) (ho : s.indices 56003=output)
    (hSep : table+2*count*k*k≤output) :
    ∃ticks final,execute (batchProgram column) ticks s=some final ∧
      Halted (batchProgram column) final ∧ ticks≤clock count k ∧
      Result column k count table output s final := by
  obtain ⟨p,hp⟩:=NLASelectedCofactorBatchPrefix.prefix_correct column k count table output
    s hp hk hc ht ho
  have hInitial : Invariant column k count table output 0 s p :=
    initial column k count table output s p hp.ready hp.memory hp.indices
      (fun i _=>congrFun hp.reals i)
  obtain ⟨tl,t,he,hpc,hi,hr,hb⟩:=
    NLASelectedCofactorBatchLoop.loop_execute column k count table output count s hSep
      0 p (by omega) hp.pc hInitial
  refine ⟨21+tl,t,?_,program_halted column t hpc,?_,
    from_invariant column k count table output s t hi hr⟩
  · rw [execute_add,hp.execution,Option.bind_some]
    exact he
  · unfold clock
    omega

end NLASelectedCofactorBatchRoot
