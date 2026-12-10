module


public import SpectralRegularisation.Implementation.RootAssemblyPublicBasisTailWork
public import SpectralRegularisation.Implementation.RootAssemblyPublicTwoOutputsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPublicError
open DeterministicSpectralRegularisation NLARootAssemblyGridOrigin NLARootAssemblyPrivateArena NLABalancedRecoveryStageSequence

def publishAll (code:Program):=sequenceProgram (publishError code) storeTail

def storedBasisAt (off n k:ℕ) (old:MachineState) (i j:Fin n):ℂ:=
  readComplex (viewpoint k old).memory ((viewpoint k old).indices 150122+2*(n*n)+off) (i.val*n+j.val)

/-- End-to-end publication from any actual preceding program on the literal
input. The operands here are the words that program really stored. Its
mathematical postcondition is a separate premise of a recursive application. -/
theorem publish_all (code:Program) (n:ℕ) (A:CMatrix n) (δ:ℝ) (t:ℕ) (old:MachineState)
    (ex:execute code t (initialState n A δ)=some old) (hf:Halted code old):
    let k:=NLALiteralInputCopy.length n
    ∃ (c v:ℕ) (f:MachineState),
      execute (publishAll code) (c+1+2*t+1+v+1+(6*(2*n+4*(n*n))+16)) (initialState n A δ)=some f ∧
      Halted (publishAll code) f ∧ c≤6*k+17 ∧ v≤16*(n*n)+11 ∧
      (decodeOutput n f.memory).perturbation=storedParent n k old-A ∧
      (decodeOutput n f.memory).eigenvalues=storedValues n k old ∧
      (decodeOutput n f.memory).eigenbasis=storedBasisAt (2*n) n k old ∧
      (decodeOutput n f.memory).inverseEigenbasis=storedBasisAt (2*n+2*(n*n)) n k old :=by
  intro k
  obtain ⟨c,v,g,eg,hg,cc,cv,pert,base,dim,ptr,copy⟩:=publish_error_frame code n A δ t old ex hf
  obtain ⟨last,el,hl,vals,low⟩:=output_tail n g dim base
  have full:=execute_sequence (publishError code) storeTail (initialState n A δ) g last _ _ eg hg el
  let dst:=2*(n*n)
  let count:=2*n+4*(n*n)
  let p:=old.indices (bank 0 150122)
  have tail (j:ℕ) (hj:j<count):last.memory (dst+j)=old.memory (k+4*(p+dst+j)):=by
    have r:=vals j hj
    change last.memory (dst+j)=g.memory (g.indices 0+g.indices 0+4*(g.indices parentSlot+dst)+4*j) at r
    rw [base,ptr] at r
    change last.memory (dst+j)=g.memory (k+k+4*(p+dst)+4*j) at r
    rw [show k+k+4*(p+dst)+4*j=k+(k+4*(p+dst+j)) by omega] at r
    exact r.trans (copy _ (by omega))
  have pair (off ix:ℕ) (fit:off+2*ix+1<count):
      readComplex last.memory (dst+off) ix=readComplex (viewpoint k old).memory (p+dst+off) ix:=by
    have rr:=tail (off+2*ix) (by omega)
    have ii:=tail (off+2*ix+1) fit
    apply Complex.ext
    · simpa only [readComplex,viewpoint,Nat.add_assoc] using rr
    · simpa only [readComplex,viewpoint,Nat.add_assoc] using ii
  refine ⟨_,_,_,full,halted_sequence _ _ _ hl,cc,cv,?_,?_,?_,?_⟩
  · rw [←pert]
    ext i j
    have fit:=NLAMatrixMemoryRefinement.rowMajor_lt n i.val j.val i.isLt j.isLt
    rw [Nat.mul_comm n i.val] at fit
    change readComplex last.memory 0 (i.val*n+j.val)=readComplex g.memory 0 (i.val*n+j.val)
    apply congrArg₂ Complex.mk
    · exact low _ (Or.inl (by omega))
    · exact low _ (Or.inl (by omega))
  · funext i
    have fit:i.val<n:=i.isLt
    have eq:=pair 0 i.val (by dsimp [count];omega)
    change readComplex last.memory (2*n*n) i.val=storedValues n k old i
    simpa [storedValues,p,dst,Nat.mul_assoc,viewpoint] using eq
  · ext i j
    have fit:=NLAMatrixMemoryRefinement.rowMajor_lt n i.val j.val i.isLt j.isLt
    rw [Nat.mul_comm n i.val] at fit
    have eq:=pair (2*n) (i.val*n+j.val) (by dsimp [count];omega)
    change readComplex last.memory (2*n*n+2*n) (i.val*n+j.val)=storedBasisAt (2*n) n k old i j
    simpa [storedBasisAt,p,dst,Nat.mul_assoc,viewpoint] using eq
  · ext i j
    have fit:=NLAMatrixMemoryRefinement.rowMajor_lt n i.val j.val i.isLt j.isLt
    rw [Nat.mul_comm n i.val] at fit
    have eq:=pair (2*n+2*(n*n)) (i.val*n+j.val) (by dsimp [count];omega)
    have offset:dst+(2*n+2*(n*n))=4*n*n+2*n:=by dsimp [dst];ring
    rw [offset] at eq
    change readComplex last.memory (4*n*n+2*n) (i.val*n+j.val)=storedBasisAt (2*n+2*(n*n)) n k old i j
    simpa [storedBasisAt,p,dst,Nat.mul_assoc,viewpoint] using eq

end NLARootAssemblyPublicError
end
