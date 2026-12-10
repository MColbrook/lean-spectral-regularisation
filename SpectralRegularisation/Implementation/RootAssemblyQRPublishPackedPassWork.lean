module

public import SpectralRegularisation.Implementation.RootAssemblyQRPassRegisterRoutingWork
public import SpectralRegularisation.Implementation.RootAssemblyQRPublishedNormColumnWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def normalizeCompletedPass:Program:=sequenceProgram routePackedPass packedNormalizeAndAppend

/-- Callable at the actual completed packed second pass. The routing, norm
scan, bisection and output writes are timed in the same literal execution. -/
theorem publish_completed_pass {n:ℕ} (s:MachineState) (b:ℕ) (u:EuclideanSpace ℂ (Fin n))
    (start:s.pc=0) (bits:s.indices 178103=b) (dim:s.indices 178100=n)
    (source:s.indices 178152+2*n≤s.indices 31)
    (hre:∀ i:Fin n,s.memory (s.indices 178152+2*i.val)=(u i).re)
    (him:∀ i:Fin n,s.memory (s.indices 178152+2*i.val+1)=(u i).im)
    (away:(4/5:ℝ)*((2:ℝ)^b)⁻¹≤‖u‖) (cap:‖u‖≤4):
    ∃ (t:ℕ) (f:MachineState),let d:=f.registers 14;let q:EuclideanSpace ℂ (Fin n):=(d:ℂ)⁻¹ • u
      execute normalizeCompletedPass t s=some f ∧ Halted normalizeCompletedPass f ∧
      t≤22*n+552*b+317 ∧ 0<d ∧ ‖u‖≤d ∧ d≤(1+(((2:ℝ)^b)⁻¹)^10)*‖u‖ ∧
      f.indices 107=s.indices 31 ∧ f.indices 108=s.indices 31+2*n ∧ f.indices 31=s.indices 31+2*n+2 ∧
      (∀ i:Fin n,f.memory (s.indices 31+2*i.val)=(q i).re ∧ f.memory (s.indices 31+2*i.val+1)=(q i).im) ∧
      f.memory (s.indices 31+2*n)=d ∧ f.memory (s.indices 31+2*n+1)=0 ∧
      (∀ a:ℕ,a<s.indices 31 ∨ f.indices 31≤a → f.memory a=s.memory a) ∧
      (∀ (i : ℕ), 109 ≤ i → f.indices i=s.indices i) ∧ (∀ (i : ℕ), 18 ≤ i → f.registers i=s.registers i):=by
  obtain ⟨route,st,bw,ptr,nn,mem,reals,keep⟩:=route_completed_pass s start
  let a:={routedPass s with pc:=0}
  have F:a.indices 31=s.indices 31:=keep 31 (by decide) (by decide) (by decide) (by decide)
  have address:a.indices 105=s.indices 178152:=ptr
  have memory:a.memory=s.memory:=mem
  obtain ⟨t,f,run,halt,clock,pos,lower,upperBound,qq,dd,fr,words,re,im,frame,ii,rr⟩:=
    publish_normalized_residual a b u rfl (bw.trans bits) (nn.trans dim) (by rw [address,F];exact source)
      (by simpa only [address,memory] using hre) (by simpa only [address,memory] using him) away cap
  rw [F] at qq dd fr words re im frame
  refine ⟨_,_,execute_sequence routePackedPass packedNormalizeAndAppend s (routedPass s) f 4 t route st run,
    halted_sequence _ _ _ halt,by omega,pos,lower,upperBound,qq,dd,fr,words,re,im,frame,?_,?_⟩
  · intro i hi
    exact (ii i (by omega) (by omega) (by omega)).trans (keep i (by omega) (by omega) (by omega) (by omega))
  · intro i hi
    exact (rr i hi).trans (congrFun reals i)
end NLARootMixedQR
end
