module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorTransportWork; original source SHA256
ad42708da0fe312a5101e6c7be04ce1215ad0c33445beead793db539f9fc56e1. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.SelectedCofactorBatchContractWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorTransport
open DeterministicSpectralRegularisation NLASelectedCofactorBatchContract

theorem transport (column : Bool) (k count table output : ℕ)
    (a b c d : MachineState) (h : Result column k count table output b c)
    (hMemory : b.memory=a.memory) (hIndices : b.indices=a.indices) (hReals : b.registers=a.registers)
    (hFinalMemory : d.memory=c.memory) (hFinalIndices : d.indices=c.indices)
    (hFinalReals : d.registers=c.registers) : Result column k count table output a d := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact ⟨(congrFun hFinalIndices 0).trans h.returned.rows,
      (congrFun hFinalIndices 1).trans h.returned.columns,
      (congrFun hFinalIndices 15).trans h.returned.outputPointer,
      (congrFun hFinalIndices 16).trans h.returned.rowEnd,
      (congrFun hFinalIndices 17).trans h.returned.workspaceEnd,
      (congrFun hFinalIndices 18).trans h.returned.fullEnd,
      (congrFun hFinalIndices 19).trans h.returned.scratchStart⟩
  · intro node hn
    simpa only [hMemory,hFinalMemory] using h.values node hn
  · intro x hx
    exact (congrFun hFinalMemory x).trans ((h.memoryFrame x hx).trans (congrFun hMemory x))
  · intro i hi
    exact (congrFun hFinalIndices i).trans ((h.indexFrame i hi).trans (congrFun hIndices i))
  · intro i hi
    exact (congrFun hFinalReals i).trans ((h.realFrame i hi).trans (congrFun hReals i))

end NLAFFTClientResolventQueryCofactorTransport
