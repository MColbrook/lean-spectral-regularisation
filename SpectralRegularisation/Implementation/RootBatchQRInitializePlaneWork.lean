module

public import SpectralRegularisation.Implementation.RootBatchQRQuantizedExtensionWork
public import SpectralRegularisation.Implementation.ZeroWordArrayWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def initializePlaneArgs : List Assignment := [.literal 178099 0,.add 0 178000 178099,.add 16 178004 178099]
def initializePlane := sequenceProgram (program initializePlaneArgs) NLAZeroWordArray.zeroProgram

/-- At rank zero the N primal row biases, or the N adjoint packed
columns, are all exactly zero. Both orientations use the same traversal. -/
theorem initialize_plane (adj : Bool) (a : MachineState) (pc : a.pc=0) (N bits : ℕ) (H : ℤ) (M : ℕ→ℕ→ℤ)
    (dim : a.indices 178000=N) : ∃ t f,execute initializePlane t a=some f ∧ Halted initializePlane f ∧
      t≤4*N+9 ∧ planeResident adj bits N 0 H M (a.indices 178006) (a.indices 178004) f.memory ∧
      (∀ x,x<a.indices 178004 ∨ a.indices 178004+N≤x → f.memory x=a.memory x) ∧
      (∀ k,16<k → k≠178099 → f.indices k=a.indices k) ∧ ∀ k,1≤k → f.registers k=a.registers k :=by
  obtain ⟨go,hh,_⟩:=program_correct initializePlaneArgs a pc
  let c:={run initializePlaneArgs a with pc:=0}
  have ports : c.indices 0=N ∧ c.indices 16=a.indices 178004:=by simp [c,initializePlaneArgs,run,applyAssignment,destination,value,dim]
  obtain ⟨t,f,ex,stop,_,zero,old,_,ix,re,dt⟩:=NLAZeroWordArray.zeroProgram_correct N (a.indices 178004) c rfl ports.1 ports.2
  have mem : c.memory=a.memory:=run_memory _ _
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hh ex,halted_sequence _ _ _ stop,?_,?_,fun x side=>(old x side).trans (congrFun mem x),?_,?_⟩
  · change 3+1+t≤_; omega
  · cases adj
    · refine ⟨by simp,?_⟩
      intro i hi;exact (zero i hi).trans (by simp [preparePackedMatrix])
    · refine ⟨?_,by simp⟩
      intro i hi;exact (zero i hi).trans (by simp [preparePackedMatrix])
  · intro k large ne;change f.indices k=a.indices k;rw [ix _ (by omega)];have z : k≠0:=by omega
    have h16 : k≠16:=by omega
    simp [c,initializePlaneArgs,run,applyAssignment,destination,value,Function.update_of_ne ne,Function.update_of_ne z,Function.update_of_ne h16]
  · intro k large;exact (re k large).trans (congrFun (run_reals initializePlaneArgs a) k)
end NLARootBatch.Packed
end
