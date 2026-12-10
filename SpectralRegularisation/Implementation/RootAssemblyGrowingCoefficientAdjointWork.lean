module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingRectangularAdjointWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAFFTClientCauchyDenseCanonicalData

def readLeftCoefficients:List Assignment:=[.literal 184119 0,.add 184100 132853 184119,
  .add 184101 184001 184119,.add 184102 132780 184119]
def coefficientAdjoint:=sequenceProgram (program readLeftCoefficients) freshAdjoint

theorem coefficient_adjoint (s:MachineState) (pc:s.pc=0)
    (src:s.indices 132780+2*s.indices 132853*s.indices 184001≤s.indices 31):
    let l:=s.indices 132853
    let k:=s.indices 184001
    let F:=s.indices 31
    ∃ t f,execute coefficientAdjoint t s=some f ∧ Halted coefficientAdjoint f ∧ t≤NLALocalIterationLowAdjointProgram.clock l k+21 ∧
      rawMatrix f.memory (f.indices 184103) k l=(rawMatrix s.memory (s.indices 132780) l k)ᴴ ∧
      f.indices 184103+2*k*l≤f.indices 31 ∧ F≤f.indices 31 ∧ (∀ z,z<F → f.memory z=s.memory z) ∧
      (∀ i:ℕ,120000 ≤ i → (i < 184100 ∨ 184119 < i) → f.indices i=s.indices i):=by
  intro l k F
  let a:=run readLeftCoefficients s
  let a0:MachineState:={a with pc:=0}
  have ports:a0.indices 184100=l ∧ a0.indices 184101=k ∧ a0.indices 184102=s.indices 132780 ∧ a0.indices 31=F:=by
    simp [a0,a,l,k,F,readLeftCoefficients,run,applyAssignment,destination,value,Function.update]
  obtain ⟨nr,nc,ptr,fr⟩:=ports
  have mem:a0.memory=s.memory:=run_memory _ _
  obtain ⟨v,g,ex,hg,time,addr,top,mat,old,keep⟩:=fresh_adjoint a0 rfl
    (by rw [nr,nc,ptr,fr];simpa [Nat.mul_assoc] using src)
  rw [nr,nc,ptr,mem] at mat
  rw [nr,nc,fr] at addr top
  rw [nr,nc] at time
  have go:=program_correct readLeftCoefficients s pc
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go.1 go.2.1 ex,halted_sequence _ _ _ hg,?_,mat,?_,?_,?_,?_⟩
  · change 4+1+v≤_;omega
  · change g.indices 184103+2*k*l≤g.indices 31;rw [addr,top];unfold adjointEnd;rw [Nat.mul_assoc,Nat.mul_comm k l,←Nat.mul_assoc]
  · change F≤g.indices 31;rw [top];unfold adjointEnd adjointDest;omega
  · intro z hz;exact (old z (fr ▸ hz)).trans (congrFun mem z)
  · intro i hi hOutside
    apply (keep i hi (by simp [adjointArgs,destination];omega)).trans
    change (run readLeftCoefficients s).indices i=s.indices i
    apply run_index_outside;intro x hx;simp [readLeftCoefficients] at hx;rcases hx with rfl|rfl|rfl|rfl <;> simp [destination] <;> omega
end NLARootBatch.FactoredPerturbation
end
