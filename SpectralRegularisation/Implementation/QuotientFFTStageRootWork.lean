module

public import SpectralRegularisation.Implementation.QuotientFFTStageKernelWork
public import SpectralRegularisation.Implementation.QuotientFFTStageOuterLoopWork
public import SpectralRegularisation.Implementation.QuotientFFTArrayStageWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTStageRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientFFTStageProgram NLAQuotientFFTStageGeometry NLAQuotientFFTStageInvariant
open NLAQuotientFFTStageKernel NLAQuotientFFTStageOuterLoop

def stageCode : Program := stageProgram NLARootQuotientFFTFusedButterfly.program

structure Result (D M g step source output : ℕ) (initial final : MachineState) : Prop where
  plus : ∀t,t < g → ∀j,j < M → ∀i,i < D →
    readComplex final.memory output ((t*(2*M)+j)*D+i)=
      plusValue D M g step source initial.memory t j i
  minus : ∀t,t < g → ∀j,j < M → ∀i,i < D →
    readComplex final.memory output ((t*(2*M)+j+M)*D+i)=
      minusValue D M g step source initial.memory t j i
  memoryFrame : ∀x,x < output ∨ output+bufferWords D M g ≤ x → final.memory x=initial.memory x
  indexFrame : ∀i,62100 ≤ i → final.indices i=initial.indices i
  realFrame : ∀i,10 ≤ i → final.registers i=initial.registers i

theorem stageCode_length : stageCode.length=81 := by decide

/-- Actual81-instruction whole Stockham pass. Its fixed leaf correctness is
proved internally; no semantic callback or precomputed output is supplied. -/
theorem stageCode_correct (D M g step source output : ℕ) (s : MachineState) (hp : s.pc=0)
    (hD : s.indices 55100=D) (hM : s.indices 55101=M) (hg : s.indices 55102=g)
    (hs : s.indices 55103=step) (hsrc : s.indices 55104=source) (hout : s.indices 55105=output)
    (hcap : step*(g*M) ≤ D)
    (hsep : source+bufferWords D M g ≤ output ∨ output+bufferWords D M g ≤ source) :
    ∃ticks,∃final,execute stageCode ticks s=some final ∧ Halted stageCode final ∧
      ticks ≤ stageClock D M g ∧ Result D M g step source output s final := by
  obtain ⟨ticks,f,he,hh,hclock,_hpc,hfin⟩:=stageProgram_correct
    NLARootQuotientFFTFusedButterfly.program fused_kernel_correct D M g step source output s hp
      hD hM hg hs hsrc hout hcap hsep
  refine ⟨ticks,f,he,hh,hclock,?_,?_,hfin.memoryFrame,hfin.indexFrame,hfin.realFrame⟩
  · intro t ht j hj i hi
    exact hfin.plus t ht j hj (Or.inl ht) i hi
  · intro t ht j hj i hi
    exact hfin.minus t ht j hj (Or.inl ht) i hi

theorem encoded_stage (D step s g source output : ℕ) (initial final : MachineState)
    (hD : step*(g*(2^s))=D) (hD0 : 0 < D)
    (h : Result D (2^s) g step source output initial final)
    (a : ℕ → NLAQuotientFFTPrincipalRoot.CoeffRing ℂ D)
    (hx : NLAQuotientFFTStockham.Invariant s (2*g)
      ((NLAQuotientFFTPrincipalRoot.quotientRoot ℂ D)^step) a
      (fun q=>NLAQuotientFFTCoefficientCodec.encoded D
        (fun i=>readComplex initial.memory source (q*D+i)))) :
    NLAQuotientFFTStockham.Invariant (s+1) g
      ((NLAQuotientFFTPrincipalRoot.quotientRoot ℂ D)^step) a
      (fun q=>NLAQuotientFFTCoefficientCodec.encoded D
        (fun i=>readComplex final.memory output (q*D+i))) := by
  apply NLAQuotientFFTArrayStage.coefficient_stage D step s g hD hD0 a _ _ hx
  · intro t ht j hj i hi
    exact h.plus t ht j hj i hi
  · intro t ht j hj i hi
    exact h.minus t ht j hj i hi

end NLAQuotientFFTStageRoot
