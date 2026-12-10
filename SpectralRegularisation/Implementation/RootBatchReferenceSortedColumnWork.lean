module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedLeftColumnWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedRightColumnWork
public import SpectralRegularisation.Implementation.RootBatchReferencePublishColumnWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.PrecisionGroups
  NLAFastL1RecordMemory NLARootIndividualReference NLARootBatch.ReferencePrecision

def columnProgram (left:Bool) := sequenceProgram (if left then sortedLeftProgram else sortedRightProgram) closeColumn
structure Column {n:ℕ} (left:Bool) (level:Fin n→ℕ) (s:MachineState) (i:Fin n) (f:MachineState) : Prop where
  dimension : f.indices 178100=n
  rank : f.indices 178101=i.val
  bits : f.indices 178103=2^orderedLevel level i
  destination : f.indices 178120=if left then s.indices 31+2*n else s.indices 31
  span : f.indices 178120+2*n=f.indices 31
  words : ∀ j:Fin n, NLAPolynomialDegree.readComplex f.memory (f.indices 178120) j.val=
    if left then star (physicalW n s (sortedPermutation level i) j)/
      (Complex.ofReal ((2:ℝ)^NLARootRealDyadicCount.ceiling (rowLength (physicalW n s) (sortedPermutation level i))))
    else physicalX n s j (sortedPermutation level i)
  pole : (⟨f.registers 171226,f.registers 171227⟩:ℂ)=
    if left then star (physicalValues n s (sortedPermutation level i)) else physicalValues n s (sortedPermutation level i)
  prefix_memory : ∀ x, x<s.indices 31 → f.memory x=s.memory x

/-- One fixed program per orientation, with genuine sorted reference
fields. Its output has the dimension, sorted rank, precision, contiguous
span and original reference column needed by the two-pass QR routine. -/
theorem column_from_sorted {n:ℕ} (left:Bool) (levels:Fin n→ℕ) (s:MachineState) (pc:s.pc=0)
    (rows:ReadsRows s.memory (s.indices 114352) (sortedPrecisionRecords levels))
    (i:Fin n) (rank:s.indices 178101=i.val) (dimension:s.indices 178100=n)
    (rightSpace:s.indices 120002+2*n*n+2*n≤s.indices 31) (leftSpace:s.indices 120003+2*n*n≤s.indices 31)
    (squares:∀ j:Fin n,s.memory (s.indices 114003+2*j.val)=(rowLength (physicalW n s) j)^2) :
    let orig:=sortedPermutation levels i
    let bits:=2^orderedLevel levels i
    let w:=rowLength (physicalW n s) orig
    ∃ t f, execute (columnProgram left) t s=some f ∧ Halted (columnProgram left) f ∧
      t≤136+83*n+3*NLARootRealDyadicCount.ceiling w+11*(Nat.clog 2 (orig.val+1)+Nat.clog 2 (bits+1)) ∧
      Column left levels s i f := by
  intro orig bits w
  cases left
  · obtain ⟨t,f,ex,hh,cost,dst,rank',bits',dim,words,pole,old⟩:=right_from_sorted levels s pc rows i rank dimension rightSpace
    obtain ⟨g,eg,hg,span,ix,mem,regs⟩:=append_public_front _ ex hh
    have dest:=ix 178120 (by decide) (by decide)
    have dimG: g.indices 178100=n:=(ix 178100 (by decide) (by decide)).trans dim
    refine ⟨_,g,eg,hg,?_,dimG,(ix 178101 (by decide) (by decide)).trans rank',
      (ix 178103 (by decide) (by decide)).trans bits',dest.trans dst,?_,?_,?_,?_⟩
    · change t≤98+28*n+11*(Nat.clog 2 (orig.val+1)+Nat.clog 2 (bits+1)) at cost
      omega
    · rw [span,dimG]
    · intro j;simpa only [Bool.false_eq_true,if_false,mem,dest] using words j
    · simpa only [Bool.false_eq_true,if_false,regs] using pole
    · intro x hx;exact (congrFun mem x).trans (old x hx)
  · obtain ⟨t,f,ex,hh,cost,dst,rank',bits',dim,words,pole,old⟩:=left_from_sorted levels s pc rows i rank dimension leftSpace squares
    obtain ⟨g,eg,hg,span,ix,mem,regs⟩:=append_public_front _ ex hh
    have dest:=ix 178120 (by decide) (by decide)
    have dimG: g.indices 178100=n:=(ix 178100 (by decide) (by decide)).trans dim
    refine ⟨_,g,eg,hg,?_,dimG,(ix 178101 (by decide) (by decide)).trans rank',
      (ix 178103 (by decide) (by decide)).trans bits',dest.trans dst,?_,?_,?_,?_⟩
    · change t≤133+83*n+3*NLARootRealDyadicCount.ceiling w+11*(Nat.clog 2 (orig.val+1)+Nat.clog 2 (bits+1)) at cost
      omega
    · rw [span,dimG]
    · intro j;simpa only [if_true,mem,dest] using words j
    · simpa only [if_true,regs] using pole
    · intro x hx;exact (congrFun mem x).trans (old x hx)

end NLARootBatch.ReferenceTransport
end
