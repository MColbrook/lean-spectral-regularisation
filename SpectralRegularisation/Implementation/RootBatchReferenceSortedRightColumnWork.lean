module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedHeaderPoleWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRightFromLabelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.PrecisionGroups
  NLAFastL1RecordMemory NLARootIndividualReference

def sortedRightProgram := sequenceProgram (headerWithPole false) (situatedProgram false)

theorem right_from_sorted {n:ℕ} (levels:Fin n→ℕ) (s:MachineState) (pc:s.pc=0)
    (rows:ReadsRows s.memory (s.indices 114352) (sortedPrecisionRecords levels))
    (i:Fin n) (rank:s.indices 178101=i.val) (dim:s.indices 178100=n)
    (space:s.indices 120002+2*n*n+2*n≤s.indices 31) :
    let orig:=sortedPermutation levels i
    let bits:=2^orderedLevel levels i
    ∃ t f, execute sortedRightProgram t s=some f ∧ Halted sortedRightProgram f ∧
      t≤98+28*n+11*(Nat.clog 2 (orig.val+1)+Nat.clog 2 (bits+1)) ∧
      f.indices 178120=s.indices 31 ∧ f.indices 178101=i.val ∧ f.indices 178103=bits ∧ f.indices 178100=n ∧
      (∀ j:Fin n, NLAPolynomialDegree.readComplex f.memory (f.indices 178120) j.val=physicalX n s j orig) ∧
      (⟨f.registers 171226,f.registers 171227⟩:ℂ)=physicalValues n s orig ∧
      (∀ x, x<s.indices 31 → f.memory x=s.memory x) := by
  intro orig bits
  obtain ⟨u,b,eb,hb,uc,label,bit,rank',dim',front,_,xp,_,mem,pole⟩:=sorted_header_pole false levels s pc rows i rank dim
  change u≤50+11*(Nat.clog 2 (orig.val+1)+Nat.clog 2 (bits+1)) at uc
  let a:MachineState:={b with pc:=0}
  have space' : a.indices 120002+2*n*n+2*n≤a.indices 31 := by
    change b.indices 120002+2*n*n+2*n≤b.indices 31
    rwa [xp,front]
  obtain ⟨v,f,ef,hf,vc,dst,n0,n1,n2,words,frame,rx⟩:=right_from_decoded orig a rfl dim' label space'
  have X : physicalX n a=physicalX n s := by
    unfold physicalX
    change NLAFFTClientCauchyDenseCanonicalData.rawMatrix b.memory (b.indices 120002) n n=_
    rw [mem,xp]
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ eb hb ef,halted_sequence _ _ _ hf,by omega,
    dst.trans front,n1.trans rank',n2.trans bit,n0,?_,?_,?_⟩
  · intro j
    change NLAPolynomialDegree.readComplex f.memory (f.indices 178120) j.val=_
    simpa only [X] using words j
  · change (⟨f.registers 171226,f.registers 171227⟩:ℂ)=_
    rw [rx 171226 (by decide),rx 171227 (by decide)]
    exact pole
  · intro x hx
    exact (frame x (by change x<b.indices 31;rwa [front])).trans (congrFun mem x)

end NLARootBatch.ReferenceTransport
end
