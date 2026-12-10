module

public import SpectralRegularisation.Implementation.GeneralRectangularProductRootWork
public import SpectralRegularisation.Implementation.RootBatchConvertedGroupFactorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAFFTClientCauchyDenseCanonicalData
  NLAGeneralRectangularProductRoot NLAGeneralRectangularProductProgram NLAGeneralRectangularProductWords

def productArgs:List Assignment:=[.literal 184209 0,.add 47014 184200 184209,.add 47001 184201 184209,
  .add 47000 184202 184209,.add 47002 184203 184209,.add 47003 184204 184209,.add 47004 31 184209,.add 184205 31 184209]
def productFinish:List Assignment:=[.literal 184209 0,.add 31 16 184209]
def freshProduct:=sequenceProgram (sequenceProgram (program productArgs) matrixProgram) (program productFinish)

/-- Ordinary three-dimensional rectangular multiplication on fresh memory.
No rank, dimension positivity, or matrix invertibility precondition is needed. -/
theorem fresh_product (s:MachineState) (pc:s.pc=0)
    (spanK:s.indices 184203+2*s.indices 184200*s.indices 184202≤s.indices 31)
    (spanL:s.indices 184204+2*s.indices 184202*s.indices 184201≤s.indices 31):
    let m:=s.indices 184200
    let n:=s.indices 184201
    let k:=s.indices 184202
    let F:=s.indices 31
    ∃ t f,execute freshProduct t s=some f ∧ Halted freshProduct f ∧
      t=clock m n k+12 ∧ f.indices 184205=F ∧ f.indices 31=F+2*m*n ∧
      rawMatrix f.memory F m n=rawMatrix s.memory (s.indices 184203) m k * rawMatrix s.memory (s.indices 184204) k n ∧
      (∀ z,z<F → f.memory z=s.memory z) ∧
      (∀ i:ℕ,120000 ≤ i → i≠184205 → i≠184209 → f.indices i=s.indices i):=by
  intro m n k F
  let a:=run productArgs s
  let a0:MachineState:={a with pc:=0}
  have ports:a0.indices 47014=m ∧ a0.indices 47000=k ∧ a0.indices 47001=n ∧
      a0.indices 47002=s.indices 184203 ∧ a0.indices 47003=s.indices 184204 ∧ a0.indices 47004=F ∧ a0.indices 184205=F:=by
    simp [a0,a,m,n,k,F,productArgs,run,applyAssignment,destination,value,Function.update]
  have am:a0.memory=s.memory:=run_memory _ _
  obtain ⟨hm,hk,hn,hK,hL,hF,hout⟩:=ports
  obtain ⟨b,ex,hb,_,_,_,_,end16,_,words,old,nat,_⟩:=matrixProgram_correct m n k _ _ F a0 rfl hm hk hn hK hL hF spanK spanL
  let b0:MachineState:={b with pc:=0}
  let f:=run productFinish b0
  have fin:=program_correct productFinish b0 rfl
  have fm:f.memory=b.memory:=run_memory _ _
  have ix(i:ℕ)(ne:i≠184209)(nf:i≠31):f.indices i=b.indices i:=by
    change (run productFinish b0).indices i=b0.indices i
    apply run_index_outside;intro x hx;simp [productFinish] at hx;rcases hx with rfl|rfl <;> simp [destination,ne,nf]
  have top:f.indices 31=F+2*m*n:=by simpa [f,b0,productFinish,run,applyAssignment,destination,value,Function.update] using end16
  have go:=program_correct productArgs s pc
  have first:=execute_sequence _ _ _ _ _ _ _ go.1 go.2.1 ex
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first (halted_sequence _ _ _ hb) fin.1,halted_sequence _ _ _ fin.2.1,?_,
    ((ix _ (by decide) (by decide)).trans (nat _ (by decide))).trans hout,top,?_,?_,?_⟩
  · change 8+1+clock m n k+1+2=clock m n k+12;omega
  · change rawMatrix f.memory F m n=_;rw [fm]
    ext i j
    have val:=words i.val i.isLt j.val j.isLt
    unfold entryValue at val
    rw [Finset.sum_range] at val
    simpa [rawMatrix,Matrix.mul_apply,am] using val
  · intro z hz;change f.memory z=s.memory z;rw [fm,old _ (Or.inl hz),am]
  · intro i hi ne nf
    apply ((ix i nf (by omega)).trans (nat _ (by omega))).trans
    change (run productArgs s).indices i=s.indices i
    apply run_index_outside;intro x hx;simp [productArgs] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [destination] <;> omega
end NLARootBatch.FactoredPerturbation
end
