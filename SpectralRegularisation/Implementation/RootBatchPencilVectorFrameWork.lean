module

public import SpectralRegularisation.Implementation.RootBatchPhaseInputMemoryWork

@[expose] public section

/-! Only high record-descriptor addresses are required to transfer all
four retained input vectors through the FFT characteristic-pair kernel. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log
open DeterministicSpectralRegularisation

theorem fft_input_vectors_frame {n top : ℕ} {a f : MachineState} (span : InputSpan n top a)
    (mem : ∀ i,i<top → f.memory i=a.memory i) (ix : ∀ i,50300 ≤ i → f.indices i=a.indices i) :
    (inputTerm n f).a=(inputTerm n a).a ∧ (inputTerm n f).b=(inputTerm n a).b ∧
      (inputTerm n f).u0=(inputTerm n a).u0 ∧ (inputTerm n f).v0=(inputTerm n a).v0 := by
  refine ⟨?_,?_,?_,?_⟩
  · funext i;unfold inputTerm;rw [ix 130803 (by decide)];exact read_before _ _ mem span.a i
  · funext i;unfold inputTerm;rw [ix 130804 (by decide)];exact read_before _ _ mem span.b i
  · funext i;unfold inputTerm;rw [ix 130805 (by decide)];apply mem;have:=i.isLt;have:=span.u;omega
  · funext i;unfold inputTerm;rw [ix 130806 (by decide)];apply mem;have:=i.isLt;have:=span.v;omega


end NLARootBatch.Log
end
