module

public import SpectralRegularisation.Implementation.QuotientFFTStageExecutionWork
public import SpectralRegularisation.Implementation.RootQuotientFFTFusedExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTStageKernel
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientFFTStageExecution NLAQuotientFFTStageInvariant

/-- The static callback in the generic loop certificate is discharged by
the actual fixed39-instruction program and its independently reviewed proof. -/
theorem fused_kernel_correct : KernelCorrect NLARootQuotientFFTFusedButterfly.program := by
  intro D shift left right low high s hp hD hs hA hB hC hE hshift hAC hBC hAE hBE hCE
  have hi : NLARootQuotientFFTFusedButterfly.InputData D shift left right low high s :=
    ⟨hD,hs,hA,hB,hC,hE,hshift,Or.comm.mp hAC,Or.comm.mp hAE,
      Or.comm.mp hBC,Or.comm.mp hBE,hCE⟩
  obtain ⟨f,he,hh,_hpc,hf⟩:=NLARootQuotientFFTFusedButterfly.fusedProgram_correct D shift left right low high s hp hi
  have hfun : NLARootQuotientFFTFusedButterfly.complexAt s.memory right=
      (fun k=>readComplex s.memory right k) := by
    funext k
    rfl
  refine ⟨29*D+3*shift+5,f,he,hh,NLARootQuotientFFTFusedButterfly.fusedProgram_clock_bound D shift left right low high s hi,?_⟩
  refine ⟨?_,?_,hf.memoryFrame,hf.indexFrame,hf.realFrame⟩
  · intro i hi
    have h:=hf.plus i hi
    rw [hfun] at h
    exact h
  · intro i hi
    have h:=hf.minus i hi
    rw [hfun] at h
    exact h

end NLAQuotientFFTStageKernel
