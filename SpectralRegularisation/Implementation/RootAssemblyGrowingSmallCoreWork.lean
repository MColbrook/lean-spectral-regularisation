module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingDoubleCoreProductWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingCoefficientAdjointWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAFFTClientCauchyDenseCanonicalData
def smallCore:=sequenceProgram coefficientAdjoint doubleCoreProduct
def smallCoreClock (r l k:ℕ):ℕ:=NLALocalIterationLowAdjointProgram.clock l k+
  NLAGeneralRectangularProductProgram.clock r k k+NLAGeneralRectangularProductProgram.clock r l k+61

/-- Store the ordinary unrounded core C*K*Dᴴ of the two executed compacted factors. -/
theorem build_small_core (s:MachineState) (pc:s.pc=0)
    (cspan:s.indices 184022+2*s.indices 184020*s.indices 184001≤s.indices 31)
    (wspan:s.indices 184004+2*s.indices 184001*s.indices 184001≤s.indices 31)
    (dspan:s.indices 132780+2*s.indices 132853*s.indices 184001≤s.indices 31):
    let r:=s.indices 184020
    let k:=s.indices 184001
    let l:=s.indices 132853
    let old:=s.indices 31
    ∃ t f,execute smallCore t s=some f ∧ Halted smallCore f ∧ t≤smallCoreClock r l k ∧
      rawMatrix f.memory (f.indices 184205) r l=rawMatrix s.memory (s.indices 184022) r k*
        rawMatrix s.memory (s.indices 184004) k k*(rawMatrix s.memory (s.indices 132780) l k)ᴴ ∧
      f.indices 184205+2*r*l≤f.indices 31 ∧ old≤f.indices 31 ∧ (∀z,z<old → f.memory z=s.memory z) ∧
      (∀ i:ℕ,120000 ≤ i → (i < 184100 ∨ 184219 < i) → f.indices i=s.indices i):=by
  intro r k l old
  obtain ⟨u,a,ex,ha,time,mat,span,grow,mem,frame⟩:=coefficient_adjoint s pc dspan
  let a0:MachineState:={a with pc:=0}
  have rr:a0.indices 184020=r:=frame _ (by decide) (by decide)
  have kr:a0.indices 184001=k:=frame _ (by decide) (by decide)
  have lr:a0.indices 132853=l:=frame _ (by decide) (by decide)
  have cp:a0.indices 184022=s.indices 184022:=frame _ (by decide) (by decide)
  have wp:a0.indices 184004=s.indices 184004:=frame _ (by decide) (by decide)
  obtain ⟨v,f,go,hf,paid,words,finalSpan,growV,prior,keep⟩:=two_core_products a0 rfl
    (by rw [rr,kr,cp];exact cspan.trans grow) (by rw [kr,wp];exact wspan.trans grow) (by rw [kr,lr];exact span)
  rw [rr,kr,lr] at paid
  rw [rr,lr] at finalSpan
  rw [rr,kr,lr,cp,wp] at words
  have cr:rawMatrix a0.memory (s.indices 184022) r k=rawMatrix s.memory (s.indices 184022) r k:=
    NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ mem cspan
  have wr:rawMatrix a0.memory (s.indices 184004) k k=rawMatrix s.memory (s.indices 184004) k k:=
    NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ mem wspan
  have dr:rawMatrix a0.memory (a0.indices 184103) k l=(rawMatrix s.memory (s.indices 132780) l k)ᴴ:=mat
  rw [cr,wr,dr] at words
  change u≤NLALocalIterationLowAdjointProgram.clock l k+21 at time
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex ha go,halted_sequence _ _ _ hf,?_,
    words,finalSpan,grow.trans growV,fun z hz=>(prior z (hz.trans_le grow)).trans (mem z hz),?_⟩
  · unfold smallCoreClock;omega
  · intro i hi away
    exact (keep i hi (by simp;omega)).trans (frame _ hi (by omega))
end NLARootBatch.FactoredPerturbation
end
