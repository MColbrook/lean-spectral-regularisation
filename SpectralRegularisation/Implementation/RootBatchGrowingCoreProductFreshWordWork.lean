module

public import SpectralRegularisation.Implementation.RootBatchGrowingCoreProductsWorkspaceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAFFTClientCauchyDenseCanonicalData
/-- Workspace refinement of the checked RootAssemblyGrowingDoubleCoreProductWork.two_core_products execution. -/
theorem two_core_products_above_entry (s:MachineState) (pc:s.pc=0)
    (cspan:s.indices 184022+2*s.indices 184020*s.indices 184001≤s.indices 31)
    (wspan:s.indices 184004+2*s.indices 184001*s.indices 184001≤s.indices 31)
    (dspan:s.indices 184103+2*s.indices 184001*s.indices 132853≤s.indices 31):
    let r:=s.indices 184020
    let k:=s.indices 184001
    let l:=s.indices 132853
    let old:=s.indices 31
    ∃ t f,execute doubleCoreProduct t s=some f ∧ Halted doubleCoreProduct f ∧
      f.indices 31=old+2*r*k+2*r*l ∧
      t=NLAGeneralRectangularProductProgram.clock r k k+NLAGeneralRectangularProductProgram.clock r l k+39 ∧
      rawMatrix f.memory (f.indices 184205) r l=rawMatrix s.memory (s.indices 184022) r k*
        rawMatrix s.memory (s.indices 184004) k k*rawMatrix s.memory (s.indices 184103) k l ∧
      f.indices 184205+2*r*l≤f.indices 31 ∧ old≤f.indices 31 ∧ (∀z,z<old → f.memory z=s.memory z) ∧
      (∀ i:ℕ,120000 ≤ i → i∉[184200,184201,184202,184203,184204,184205,184209,184219] → f.indices i=s.indices i) ∧ old≤f.indices 184205:=by
  intro r k l old
  obtain ⟨u,a,ex,ha,time,ptr,top,mat,mem,frame⟩:=multiply_coefficients false s pc cspan wspan
  let a0:MachineState:={a with pc:=0}
  have kr:a0.indices 184001=k:=frame _ (by decide) (by decide)
  have rr:a0.indices 184020=r:=frame _ (by decide) (by decide)
  have lr:a0.indices 132853=l:=frame _ (by decide) (by decide)
  have dp:a0.indices 184103=s.indices 184103:=frame _ (by decide) (by decide)
  have firstAddr:a0.indices 184205=old:=ptr
  have firstEnd:a0.indices 31=old+2*r*k:=top
  have grow:old≤a0.indices 31:=by rw [firstEnd];omega
  have leftSpan:a0.indices (coreLeft true)+2*a0.indices 184020*a0.indices 184001≤a0.indices 31:=by
    change a0.indices 184205+_≤_;rw [firstAddr,rr,kr,firstEnd]
  have rightSpan:a0.indices (coreRight true)+2*a0.indices 184001*a0.indices (coreCols true)≤a0.indices 31:=by
    change a0.indices 184103+2*a0.indices 184001*a0.indices 132853≤_;rw [dp,kr,lr];exact dspan.trans grow
  obtain ⟨v,f,go,hf,paid,out,finalTop,val,prior,kept⟩:=multiply_coefficients true a0 rfl leftSpan rightSpan
  change v=NLAGeneralRectangularProductProgram.clock (a0.indices 184020) (a0.indices 132853) (a0.indices 184001)+19 at paid
  rw [rr,lr,kr] at paid
  change u=NLAGeneralRectangularProductProgram.clock r k k+19 at time
  change f.indices 31=a0.indices 31+2*a0.indices 184020*a0.indices 132853 at finalTop
  rw [rr,lr] at finalTop
  have atleft:rawMatrix a0.memory (a0.indices 184205) r k=rawMatrix s.memory (s.indices 184022) r k*rawMatrix s.memory (s.indices 184004) k k:=by rw [firstAddr];exact mat
  have atright:rawMatrix a0.memory (a0.indices 184103) k l=rawMatrix s.memory (s.indices 184103) k l:=by
    rw [dp];exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ mem dspan
  change rawMatrix f.memory (a0.indices 31) (a0.indices 184020) (a0.indices 132853)=rawMatrix a0.memory (a0.indices 184205) (a0.indices 184020) (a0.indices 184001)*rawMatrix a0.memory (a0.indices 184103) (a0.indices 184001) (a0.indices 132853) at val
  rw [rr,kr,lr,atleft,atright] at val
  have grown:a0.indices 31≤f.indices 31:=by rw [finalTop];omega
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex ha go,halted_sequence _ _ _ hf,by change f.indices 31=_;rw [finalTop,firstEnd],by omega,?_,?_,grow.trans grown,
    fun z hz=>(prior z (hz.trans_le grow)).trans (mem z hz),fun i hi ni=>(kept _ hi ni).trans (frame _ hi ni),?_⟩
  · change rawMatrix f.memory (f.indices 184205) r l=_;rw [out];exact val
  · change f.indices 184205+2*r*l≤f.indices 31;rw [out,finalTop]
  · change old≤f.indices 184205
    rw [out];exact grow
end NLARootBatch.FactoredPerturbation
end
