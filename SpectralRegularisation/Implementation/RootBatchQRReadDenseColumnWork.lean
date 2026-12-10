module

public import SpectralRegularisation.Implementation.RootBatchQRConjugateColumnWork
public import SpectralRegularisation.Implementation.RootBatchQRAppendProgressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient NLANaturalIndexCode NLABalancedRecoveryStageSequence
def qrDenseColumnBase (a : MachineState) (N j : ℕ):=a.indices 178110+2*(j*N)
def qrLoadColumnArgs : List Assignment:=[.mul 178098 178101 178100,.add 178098 178098 178098,.add 107 178110 178098]
def qrReadColumn:=sequenceProgram (program qrLoadColumnArgs) qrCopyColumn
theorem qr_read_dense_column {N j : ℕ} (a : MachineState) (pc : a.pc=0) (dim : a.indices 178100=N) (rank : a.indices 178101=j)
    (span : qrDenseColumnBase a N j+2*N≤a.indices 31) :
    ∃ t f,execute qrReadColumn t a=some f ∧ Halted qrReadColumn f ∧ t≤49*N+53 ∧
      f.indices 178160=qrDenseColumnBase a N j ∧ f.indices 178161=a.indices 31 ∧ f.indices 31=a.indices 31+2*N ∧
      (∀ i<N,complexWord f.memory (f.indices 178160+2*i)=complexWord a.memory (qrDenseColumnBase a N j+2*i)) ∧
      (∀ i<N,complexWord f.memory (f.indices 178161+2*i)=star (complexWord a.memory (qrDenseColumnBase a N j+2*i))) ∧
      QRTableFrame a f ∧ ∀ k,178162≤k → f.indices k=a.indices k:=by
  obtain ⟨go,hh,_⟩:=program_correct qrLoadColumnArgs a pc
  let c:={run qrLoadColumnArgs a with pc:=0}
  have ptr : c.indices 107=qrDenseColumnBase a N j:=by simp [c,qrLoadColumnArgs,qrDenseColumnBase,run,applyAssignment,destination,value,rank,dim];ring
  have high (k : ℕ) (h : 178100≤k) : c.indices k=a.indices k:=by
    have u : k≠107:=by omega
    have v : k≠178098:=by omega
    simp [c,qrLoadColumnArgs,run,applyAssignment,destination,value,Function.update_of_ne u,Function.update_of_ne v]
  have top : c.indices 31=a.indices 31:=by simp [c,qrLoadColumnArgs,run,applyAssignment,destination,value]
  have mem : c.memory=a.memory:=run_memory _ _
  have fr : QRTableFrame a c:=⟨top.ge,fun x _=>congrFun mem x,fun k hk _ _ _=>high k hk,fun k _=>congrFun (run_reals qrLoadColumnArgs a) k⟩
  obtain ⟨t,f,ex,hs,ct,initial,conj,front,pairs,ff,high2⟩:=qr_conjugate_column c rfl N ((high _ (by decide)).trans dim)
    (by rw [ptr,top];exact span)
  have after:=fr.trans ff
  simp only [ptr,top,mem] at initial conj front pairs
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hh ex,halted_sequence _ _ _ hs,by change 3+1+t≤_;omega,initial,conj,front,?_,?_,?_,?_⟩
  · intro i hi;change complexWord f.memory (f.indices 178160+2*i)=_;rw [initial]
    apply Complex.ext <;> apply after.oldmem <;> omega
  · intro i hi;change complexWord f.memory (f.indices 178161+2*i)=_;exact pairs i hi
  · exact ⟨after.frontier,after.oldmem,after.indices,after.reals⟩
  · intro k hk;exact (high2 k hk).trans (high k (by omega))
end NLARootBatch.Packed
end
