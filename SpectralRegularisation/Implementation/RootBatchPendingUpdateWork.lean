module

public import SpectralRegularisation.Implementation.RootBatchPendingSumsWork
public import SpectralRegularisation.Implementation.RootBatchPendingExecutionWork

@[expose] public section

/-! A single fixed charged program appends an accepted parameter and its
actual and nominal factors. Decoding the retained buffers gives exactly
the two distinct rank-one updates at every pending history length. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log
open DeterministicSpectralRegularisation

theorem physical_update {n base k : ℕ} (B E X W : CMatrix n) (a : MachineState) (pc : a.pc=0)
    (dim : a.indices 130800=n) (book : a.indices 130801=base) (count : a.indices 130802=k)
    (away : SourcesAway n (recordBase n base k) a) :
    ∃ t f,execute appendCode t a=some f ∧ Halted appendCode f ∧ t≤36*n+75 ∧ f.indices 130802=k+1 ∧
      currentMatrix B X W base (k+1) f.memory=currentMatrix B X W base k a.memory+actual X W (inputTerm n a) ∧
      proxyMatrix E base (k+1) f.memory=proxyMatrix E base k a.memory+nominal (inputTerm n a) ∧
      Packet n (recordBase n base k) a f.memory ∧ f.indices 0=n ∧ f.indices 31=a.indices 31 ∧
      f.indices 130800=n ∧ f.indices 130801=base ∧ f.indices 15=a.indices 15 ∧ f.indices 16=a.indices 16 := by
  subst n base k
  obtain ⟨t,f,ex,h,clk,pack,ck,nn,bb,nn0,ff,x,y⟩:=append_record a pc away
  have both:=pending_sum_update B E X W a f.memory pack
  exact ⟨t,f,ex,h,clk,ck,both.1,both.2,pack,nn0,ff,nn,bb,x,y⟩

end NLARootBatch.Log
end
