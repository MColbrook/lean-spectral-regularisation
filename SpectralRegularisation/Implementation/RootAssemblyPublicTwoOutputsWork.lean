module


public import SpectralRegularisation.Implementation.RootAssemblyPublicErrorFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyPublicEigenvalueCopyWork
public import SpectralRegularisation.Implementation.RootAssemblyLiteralSpectrumMatrixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPublicError
open DeterministicSpectralRegularisation NLARootAssemblyGridOrigin NLARootAssemblyPrivateArena NLABalancedRecoveryStageSequence

def publishValues (code:Program):=sequenceProgram (publishError code) storeValues

theorem publish_two (code:Program) (n:ℕ) (A:CMatrix n) (δ:ℝ) (t:ℕ) (old:MachineState)
    (ex:execute code t (initialState n A δ)=some old) (hf:Halted code old):
    let k:=NLALiteralInputCopy.length n
    ∃ (c v:ℕ) (f:MachineState),execute (publishValues code) (c+1+2*t+1+v+1+(12*n+14)) (initialState n A δ)=some f ∧
      Halted (publishValues code) f ∧ c≤6*k+17 ∧ v≤16*(n*n)+11 ∧
      (decodeOutput n f.memory).perturbation=storedParent n k old-A ∧
      (decodeOutput n f.memory).eigenvalues=storedValues n k old :=by
  intro k
  obtain ⟨c,v,g,eg,hg,cc,cv,pert,base,dim,ptr,copy⟩:=publish_error_frame code n A δ t old ex hf
  obtain ⟨last,el,hl,vals,low⟩:=output_values n g dim base
  have full:=execute_sequence (publishError code) storeValues (initialState n A δ) g last _ _ eg hg el
  refine ⟨_,_,_,full,halted_sequence _ _ _ hl,cc,cv,?_,?_⟩
  · rw [←pert]
    ext i j
    let pos:=2*(i.val*n+j.val)
    have fit:=NLAMatrixMemoryRefinement.rowMajor_lt n i.val j.val i.isLt j.isLt
    rw [Nat.mul_comm n i.val] at fit
    change readComplex last.memory 0 (i.val*n+j.val)=readComplex g.memory 0 (i.val*n+j.val)
    apply congrArg₂ Complex.mk
    · exact low _ (Or.inl (by omega))
    · exact low _ (Or.inl (by omega))
  · funext i
    let p:=old.indices (bank 0 150122)
    let dst:=2*(n*n)
    have word (j:ℕ) (hj:j<2*n):last.memory (dst+j)=old.memory (k+4*(p+dst+j)):=by
      have r:=vals j hj
      change last.memory (dst+j)=g.memory (g.indices 0+g.indices 0+4*(g.indices parentSlot+dst)+4*j) at r
      rw [base,ptr] at r
      change last.memory (dst+j)=g.memory (k+k+4*(p+dst)+4*j) at r
      rw [show k+k+4*(p+dst)+4*j=k+(k+4*(p+dst+j)) by omega] at r
      exact r.trans (copy _ (by omega))
    have rr:=word (2*i.val) (by have lt:=i.isLt;omega)
    have ii:=word (2*i.val+1) (by have lt:=i.isLt;omega)
    change readComplex last.memory (2*n*n) i.val=storedValues n k old i
    apply Complex.ext
    · simpa [readComplex,storedValues,viewpoint,dst,p,Nat.mul_assoc,Nat.add_assoc] using rr
    · simpa [readComplex,storedValues,viewpoint,dst,p,Nat.mul_assoc,Nat.add_assoc] using ii

end NLARootAssemblyPublicError
end
