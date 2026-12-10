module

public import SpectralRegularisation.Implementation.RootBatchQRAppendSetupWork
public import SpectralRegularisation.Implementation.RootBatchQRInitializePlaneWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def qrAllocatePlanesArgs : List Assignment:=[
  .literal 178099 0,.literal 178098 8,.add 178130 31 178099,.add 178132 178130 178100,
  .add 178131 178132 178100,.add 178133 178131 178100,.add 178140 178133 178100,
  .add 178142 178140 178100,.add 178141 178142 178100,.add 178143 178141 178100,
  .mul 0 178098 178100,.add 16 31 178099,.add 31 31 0]
def qrAllocatePlanes:=sequenceProgram (program qrAllocatePlanesArgs) NLAZeroWordArray.zeroProgram
def qrTableOffset (adj imag bias : Bool):ℕ:=(if adj then 4 else 0)+(if imag then 2 else 0)+(if bias then 1 else 0)
def qrTablePort (adj imag bias : Bool):ℕ:=if bias then qrPackedBias adj imag else qrPackedColumn adj imag
theorem qr_allocate_planes (a : MachineState) (pc : a.pc=0) (N : ℕ) (dim : a.indices 178100=N) :
    ∃ t f,execute qrAllocatePlanes t a=some f ∧ Halted qrAllocatePlanes f ∧ t≤32*N+19 ∧
      f.indices 31=a.indices 31+8*N ∧
      (∀ adj imag bias,f.indices (qrTablePort adj imag bias)=a.indices 31+qrTableOffset adj imag bias*N) ∧
      (∀ adj imag bias,∀ i<N,f.memory (f.indices (qrTablePort adj imag bias)+i)=0) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ (∀ k,178150≤k → f.indices k=a.indices k) ∧
      ∀ k,1≤k → f.registers k=a.registers k:=by
  obtain ⟨e,h,_⟩:=program_correct qrAllocatePlanesArgs a pc
  let c:={run qrAllocatePlanesArgs a with pc:=0}
  have ports : c.indices 0=8*N ∧ c.indices 16=a.indices 31 ∧ c.indices 31=a.indices 31+8*N:=by
    simp [c,qrAllocatePlanesArgs,run,applyAssignment,destination,value,dim]
  have tab (adj imag bias : Bool) : c.indices (qrTablePort adj imag bias)=a.indices 31+qrTableOffset adj imag bias*N:=by
    cases adj <;> cases imag <;> cases bias <;> simp [qrTablePort,qrPackedBias,qrPackedColumn,qrMatrixPort,qrTableOffset,c,qrAllocatePlanesArgs,run,applyAssignment,destination,value,dim] <;> omega
  obtain ⟨t,f,ex,hh,_,zero,old,_,ix,reg,cost⟩:=NLAZeroWordArray.zeroProgram_correct (8*N) (a.indices 31) c rfl ports.1 ports.2.1
  have pubs (adj imag bias : Bool) : f.indices (qrTablePort adj imag bias)=a.indices 31+qrTableOffset adj imag bias*N:=
    (ix _ (by cases adj <;> cases imag <;> cases bias <;> decide)).trans (tab adj imag bias)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ e h ex,halted_sequence _ _ _ hh,?_,(ix _ (by decide)).trans ports.2.2,pubs,?_,?_,?_,?_⟩
  · change 13+1+t≤_;omega
  · intro adj imag bias i hi;change f.memory (f.indices (qrTablePort adj imag bias)+i)=0
    rw [pubs,Nat.add_assoc];apply zero
    cases adj <;> cases imag <;> cases bias <;> simp [qrTableOffset] <;> omega
  · intro x hx;exact (old x (Or.inl hx)).trans (congrFun (run_memory qrAllocatePlanesArgs a) x)
  · intro k hk;change f.indices k=a.indices k;rw [ix _ (by omega)]
    have d0 : k≠0:=by omega
    have d1 : k≠16:=by omega
    have d2 : k≠31:=by omega
    have d3 : k≠178098:=by omega
    have d4 : k≠178099:=by omega
    have d5 : k≠178130:=by omega
    have d6 : k≠178131:=by omega
    have d7 : k≠178132:=by omega
    have d8 : k≠178133:=by omega
    have d9 : k≠178140:=by omega
    have d10 : k≠178141:=by omega
    have d11 : k≠178142:=by omega
    have d12 : k≠178143:=by omega
    simp [c,qrAllocatePlanesArgs,run,applyAssignment,destination,value,Function.update_of_ne d0,Function.update_of_ne d1,Function.update_of_ne d2,Function.update_of_ne d3,Function.update_of_ne d4,Function.update_of_ne d5,Function.update_of_ne d6,Function.update_of_ne d7,Function.update_of_ne d8,Function.update_of_ne d9,Function.update_of_ne d10,Function.update_of_ne d11,Function.update_of_ne d12]
  · intro k hk;exact (reg k hk).trans (congrFun (run_reals qrAllocatePlanesArgs a) k)
end NLARootBatch.Packed
end
