module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedHeaderPoleWork
public import SpectralRegularisation.Implementation.RootBatchReferenceLeftFromCacheWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.PrecisionGroups
  NLAFastL1RecordMemory NLARootIndividualReference NLARootBatch.ReferencePrecision

def sortedLeftProgram := sequenceProgram (headerWithPole true) scaledLeft

theorem left_from_sorted {n:ℕ} (levels:Fin n→ℕ) (s:MachineState) (pc:s.pc=0)
    (rows:ReadsRows s.memory (s.indices 114352) (sortedPrecisionRecords levels))
    (i:Fin n) (rank:s.indices 178101=i.val) (dim:s.indices 178100=n)
    (space:s.indices 120003+2*n*n≤s.indices 31)
    (squares : ∀ j:Fin n, s.memory (s.indices 114003+2*j.val)=(rowLength (physicalW n s) j)^2) :
    let orig:=sortedPermutation levels i
    let bits:=2^orderedLevel levels i
    let w:=rowLength (physicalW n s) orig
    let scale:=(2:ℝ)^NLARootRealDyadicCount.ceiling w
    ∃ t f, execute sortedLeftProgram t s=some f ∧ Halted sortedLeftProgram f ∧
      t≤133+83*n+3*NLARootRealDyadicCount.ceiling w+11*(Nat.clog 2 (orig.val+1)+Nat.clog 2 (bits+1)) ∧
      f.indices 178120=s.indices 31+2*n ∧ f.indices 178101=i.val ∧ f.indices 178103=bits ∧ f.indices 178100=n ∧
      (∀ j:Fin n, NLAPolynomialDegree.readComplex f.memory (f.indices 178120) j.val=star (physicalW n s orig j)/(scale:ℂ)) ∧
      (⟨f.registers 171226,f.registers 171227⟩:ℂ)=star (physicalValues n s orig) ∧
      (∀ x, x<s.indices 31 → f.memory x=s.memory x) := by
  intro orig bits w scale
  obtain ⟨u,b,eb,hb,uc,label,bit,rank',dim',front,normPtr,_,wp,mem,pole⟩:=sorted_header_pole true levels s pc rows i rank dim
  change u≤50+11*(Nat.clog 2 (orig.val+1)+Nat.clog 2 (bits+1)) at uc
  let a:MachineState:={b with pc:=0}
  have room : a.indices 120003+2*n*n≤a.indices 31 := by
    change b.indices 120003+2*n*n≤b.indices 31
    rwa [wp,front]
  have W : physicalW n a=physicalW n s := by
    unfold physicalW
    change NLAFFTClientCauchyDenseCanonicalData.rawMatrix b.memory (b.indices 120003) n n=_
    rw [mem,wp]
  have sq : a.memory (a.indices 114003+2*orig.val)=w^2 := by
    change b.memory (b.indices 114003+2*orig.val)=_
    rw [mem,normPtr]
    exact squares orig
  obtain ⟨v,f,ef,hf,vc,dst,n0,n1,n2,words,frame,pRe,pIm⟩:=left_from_cached_row orig a rfl dim' label w (norm_nonneg _) sq room
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ eb hb ef,halted_sequence _ _ _ hf,by omega,
    dst.trans (congrArg (fun z=>z+2*n) front),n1.trans rank',n2.trans bit,n0,?_,?_,?_⟩
  · intro j
    change NLAPolynomialDegree.readComplex f.memory (f.indices 178120) j.val=_
    simpa only [W] using words j
  · change (⟨f.registers 171226,f.registers 171227⟩:ℂ)=_
    rw [pRe,pIm]
    exact pole
  · intro x hx
    exact (frame x (by change x<b.indices 31;rwa [front])).trans (congrFun mem x)

end NLARootBatch.ReferenceTransport
end
