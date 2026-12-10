module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedHeaderWork
public import SpectralRegularisation.Implementation.RootBatchReferencePoleReadWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.PrecisionGroups
  NLAFastL1RecordMemory NLARootIndividualReference

def headerWithPole (left:Bool) := sequenceProgram headerProgram (poleProgram left)

theorem sorted_header_pole {n:ℕ} (left:Bool) (levels:Fin n→ℕ) (s:MachineState) (pc:s.pc=0)
    (rows:ReadsRows s.memory (s.indices 114352) (sortedPrecisionRecords levels))
    (i:Fin n) (rank:s.indices 178101=i.val) (dim:s.indices 178100=n) :
    let orig:=sortedPermutation levels i
    let bits:=2^orderedLevel levels i
    ∃ t f, execute (headerWithPole left) t s=some f ∧ Halted (headerWithPole left) f ∧
      t≤50+11*(Nat.clog 2 (orig.val+1)+Nat.clog 2 (bits+1)) ∧
      f.indices 1=orig.val ∧ f.indices 178103=bits ∧ f.indices 178101=i.val ∧ f.indices 178100=n ∧
      f.indices 31=s.indices 31 ∧ f.indices 114003=s.indices 114003 ∧
      f.indices 120002=s.indices 120002 ∧ f.indices 120003=s.indices 120003 ∧ f.memory=s.memory ∧
      (⟨f.registers 171226,f.registers 171227⟩:ℂ)=
        (if left then star (physicalValues n s orig) else physicalValues n s orig) := by
  intro orig bits
  obtain ⟨u,b,eb,hb,lab,bit,_,bm,ix,_,cost⟩:=sorted_header levels s pc rows i rank dim
  change u≤41+11*(Nat.clog 2 (orig.val+1)+Nat.clog 2 (bits+1)) at cost
  let a:MachineState:={b with pc:=0}
  obtain ⟨ep,hp⟩:=pole_executes left a rfl
  let f:=poleState left a
  have prev (k:ℕ) (lo:5≤k) (hi:k<171211 ∨ 171231<k) (ne:k≠178103) : b.indices k=s.indices k:=
    ix k lo (by omega) (by omega) (by omega) (by omega) ne
  have fi (k:ℕ) (x:k≠171221) (y:k≠171222) : f.indices k=b.indices k:=by
    simp [f,poleState,a,Function.update_apply,x,y]
  have joined (k:ℕ) (lo:5≤k) (hi:k<171211 ∨ 171231<k) (ne:k≠178103) : f.indices k=s.indices k:=
    (fi k (by omega) (by omega)).trans (prev k lo hi ne)
  have word:NLAPolynomialDegree.readComplex a.memory (a.indices 120004) (a.indices 1)=physicalValues n s orig:=by
    change NLAPolynomialDegree.readComplex b.memory (b.indices 120004) (b.indices 1)=_
    rw [bm,lab,prev 120004 (by decide) (Or.inl (by decide)) (by decide)]
    rfl
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ eb hb ep,halted_sequence _ _ _ hp,by omega,
    (fi 1 (by decide) (by decide)).trans lab,(fi 178103 (by decide) (by decide)).trans bit,
    (joined 178101 (by decide) (Or.inr (by decide)) (by decide)).trans rank,
    (joined 178100 (by decide) (Or.inr (by decide)) (by decide)).trans dim,
    joined 31 (by decide) (Or.inl (by decide)) (by decide),
    joined 114003 (by decide) (Or.inl (by decide)) (by decide),
    joined 120002 (by decide) (Or.inl (by decide)) (by decide),
    joined 120003 (by decide) (Or.inl (by decide)) (by decide),bm,?_⟩
  change (⟨f.registers 171226,f.registers 171227⟩:ℂ)=_
  simpa only [f,pole_value,word]

end NLARootBatch.ReferenceTransport
end
