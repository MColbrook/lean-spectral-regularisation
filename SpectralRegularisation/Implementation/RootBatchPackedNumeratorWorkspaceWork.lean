module

public import SpectralRegularisation.Implementation.RootBatchPhysicalThinFactorWorkspaceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedFactoredNumeratorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed
theorem pack_numerator_workspace {n b count w:ℕ}(left:Bool)(s f:MachineState){t:ℕ}(pc:s.pc=0)(n1:1≤n)
    (budget:(2*n)^4≤2^b)(countWord:s.indices 133022=count)(rawBits:s.indices 132702=b)
    (width:s.indices (rowWidthPort left)=w)(matrixRange:s.indices 181230+2*(count*w)≤s.indices 31)
    (run:execute (packNumeratorProgram left) t s=some f)(halt:Halted (packNumeratorProgram left) f):
    f.indices 31≤s.indices 31+thinFactorWords count w:=by
  obtain ⟨a,ea,ha,sz,w0,src,_,top,bits,mesh,shift,radix,_⟩:=raw_numerator_packing_args left s pc b rawBits
  let c:MachineState:={a with pc:=0}
  have d:c.indices 0=count:=sz.trans countWord
  have wd:c.indices 1=w:=w0.trans width
  have tc:c.indices 31=s.indices 31:=top
  have mc:c.indices 15=s.indices 181230:=src
  have room:c.indices 15+2*(c.indices 0*c.indices 1)≤c.indices 31:=by rw [d,wd,tc,mc];exact matrixRange
  obtain ⟨u,h,q,U,go,stop,_⟩:=physical_conditioned_factor_and_pack c rfl n b n1 budget bits mesh shift radix room
  have space:=thin_factor_workspace (a:=c) rfl n b n1 budget bits mesh shift radix room go stop
  have tr:=execute_sequence _ _ _ _ _ _ _ ea ha go
  have same:f=relocateState (rawNumeratorPackingArgs left).length h:=(execute_halted_trace_unique _ _ _ _ _ _ run tr halt (halted_sequence _ _ _ stop)).2
  rw [same]
  change h.indices 31≤_
  simpa only [d,wd,tc] using space
end NLARootBatch.ReferenceTransport
end
