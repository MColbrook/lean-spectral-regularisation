module

public import SpectralRegularisation.Implementation.RootBatchQREmptyPlaneSetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def qrClearArgs : List Assignment:=[.literal 178098 8,.literal 178099 0,.mul 0 178098 178100,.add 16 178130 178099]
def qrClearPlanes:=sequenceProgram (program qrClearArgs) NLAZeroWordArray.zeroProgram
theorem clear_qr_planes (a : MachineState) (pc : a.pc=0) (N b B : ℕ) (dim : a.indices 178100=N)
    (place : QRPlanePlacement a N B) (mat : Bool→Bool→ℕ→ℕ→ℝ) :
    ∃ t f,execute qrClearPlanes t a=some f ∧ Halted qrClearPlanes f ∧ t≤32*N+10 ∧
      (∀ k,qrPlaneData a k N 0 b mat f.memory) ∧ f.indices 31=a.indices 31 ∧
      (∀ x,x<B ∨ B+8*N≤x → f.memory x=a.memory x) ∧ (∀ k,178100≤k → f.indices k=a.indices k) ∧
      ∀ k,1≤k → f.registers k=a.registers k:=by
  have base : a.indices 178130=B:=by simpa [qrSlicePort,qrExtra,qrPackedColumn,qrMatrixPort,qrSlice,qrTableOffset] using place.pointers false false true
  obtain ⟨e,h,_⟩:=program_correct qrClearArgs a pc
  let c:={run qrClearArgs a with pc:=0}
  have cfg : c.indices 0=8*N ∧ c.indices 16=B ∧ c.indices 31=a.indices 31:=by simp [c,qrClearArgs,run,applyAssignment,destination,value,dim,base]
  obtain ⟨t,f,go,hh,_,zeros,old,_,ix,re,cost⟩:=NLAZeroWordArray.zeroProgram_correct (8*N) B c rfl cfg.1 cfg.2.1
  have zero (adj imag ex : Bool) (i : ℕ) (hi : i<N) : f.memory (a.indices (qrSlicePort adj imag ex)+i)=0:=by
    rw [place.pointers,Nat.add_assoc];apply zeros
    have le:=Nat.mul_le_mul_right N (show qrSlice adj imag ex+1≤8 from qr_slice_lt ..)
    rw [Nat.add_mul,one_mul] at le;omega
  have mem : c.memory=a.memory:=run_memory _ _
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ e h go,halted_sequence _ _ _ hh,?_,?_,(ix _ (by decide)).trans cfg.2.2,
    fun x hx=>(old x hx).trans (congrFun mem x),?_,fun k hk=>(re k hk).trans (congrFun (run_reals qrClearArgs a) k)⟩
  · change 4+1+t≤_;omega
  · rintro ⟨adj,imag⟩;cases adj
    · refine ⟨by simp,?_⟩;intro i hi;exact (zero false imag false i hi).trans (by simp [preparePackedMatrix])
    · refine ⟨?_,by simp⟩;intro i hi;exact (zero true imag false i hi).trans (by simp [preparePackedMatrix])
  · intro k hk;change f.indices k=a.indices k;rw [ix _ (by omega)]
    have p : k≠178098:=by omega
    have q : k≠178099:=by omega
    have r : k≠0:=by omega
    have s : k≠16:=by omega
    simp [c,qrClearArgs,run,applyAssignment,destination,value,Function.update_of_ne p,Function.update_of_ne q,Function.update_of_ne r,Function.update_of_ne s]
end NLARootBatch.Packed
end
