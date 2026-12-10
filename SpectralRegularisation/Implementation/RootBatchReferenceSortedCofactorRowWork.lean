module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorCopyRowWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedHeaderPoleWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCachedScaleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 25000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAPolynomialDegree
  NLARootBatch.ReferencePrecision NLARootBatch.PrecisionGroups NLAFastL1RecordMemory NLARootIndividualReference

def sortedNumeratorRow (left : Bool) := sequenceProgram (headerWithPole left)
  (sequenceProgram cachedScale (copyDecodedRow left))

/-- The same decoded label selects the original coefficient row, its pole and
the squared dual-length cache entry. No cofactor coordinate is permuted twice. -/
theorem sorted_numerator_row {n : ℕ} (left : Bool) (levels : Fin n→ℕ) (a : MachineState)
    (pc : a.pc=0) (rows : ReadsRows a.memory (a.indices 114352) (sortedPrecisionRecords levels))
    (i : Fin n) (rank : a.indices 178101=i.val) (dim : a.indices 178100=n)
    (squares : ∀ j : Fin n,a.memory (a.indices 114003+2*j.val)=(rowLength (physicalW n a) j)^2)
    (room : a.indices (rowSourcePort left)+2*n*a.indices (rowWidthPort left)≤a.indices 181214) :
    let orig:=sortedPermutation levels i
    let b:=2^orderedLevel levels i
    let width:=a.indices (rowWidthPort left)
    let src:=a.indices (rowSourcePort left)+2*(orig.val*width)
    let dst:=a.indices 181214
    let w:=rowLength (physicalW n a) orig
    let α:ℝ:=if left then (2:ℝ)^NLARootRealDyadicCount.ceiling w else 1
    ∃ t f, execute (sortedNumeratorRow left) t a=some f ∧ Halted (sortedNumeratorRow left) f ∧
      t≤23*width+98+3*NLARootRealDyadicCount.ceiling w+11*(Nat.clog 2 (orig.val+1)+Nat.clog 2 (b+1)) ∧
      (∀ j, j<width → NLAPolynomialDegree.readComplex f.memory dst j=(α:ℂ)*NLAPolynomialDegree.readComplex a.memory src j) ∧
      (∀ j, j<dst ∨ dst+2*width≤j → f.memory j=a.memory j) ∧
      (⟨f.registers 171226,f.registers 171227⟩:ℂ)=
        (if left then star (physicalValues n a orig) else physicalValues n a orig) := by
  intro orig b width src dst w α
  obtain ⟨u,h,eh,hh,cost,lab,_,_,_,_,normp,_,_,hm,pole⟩:=sorted_header_pole left levels a pc rows i rank dim
  have hi : ∀ (j : ℕ), 181210 ≤ j → h.indices j=a.indices j := by
    have writes : programIndexWritesBelow (headerWithPole left) 181210 := by
      cases left <;> unfold programIndexWritesBelow <;> decide
    exact execute_keeps_large_indices _ _ _ _ _ writes eh
  let g : MachineState := {h with pc:=0}
  have sq : g.memory (g.indices 114003+2*g.indices 1)=w^2 := by
    change h.memory (h.indices 114003+2*h.indices 1)=_
    rw [normp,lab,hm];exact squares orig
  obtain ⟨m,em,hd,fac,mm,mi,mr⟩:=cached_scale g rfl w (norm_nonneg _) sq
  let c : MachineState := {m with pc:=0}
  have mptr (j : ℕ) (large : 181210≤j) : c.indices j=a.indices j := (mi j (by omega)).trans (hi j large)
  have cp : c.indices (rowSourcePort left)=a.indices (rowSourcePort left) := mptr _ (by cases left <;> decide)
  have cw : c.indices (rowWidthPort left)=width := mptr _ (by cases left <;> decide)
  have cd : c.indices 181214=dst := mptr _ (by decide)
  have ci : c.indices 1=orig.val := (mi _ (by decide)).trans lab
  have cm : c.memory=a.memory := mm.trans hm
  have inside : (orig.val+1)*width≤n*width:=Nat.mul_le_mul_right width orig.isLt
  have sep : c.indices (rowSourcePort left)+2*(c.indices 1*c.indices (rowWidthPort left))+
      2*c.indices (rowWidthPort left)≤c.indices 181214 := by
    rw [cp,ci,cw,cd]
    change a.indices (rowSourcePort left)+2*n*width≤dst at room
    rw [Nat.add_mul,one_mul] at inside
    rw [Nat.mul_assoc] at room
    omega
  obtain ⟨v,f,ef,hf,vc,words,frame,_,reals⟩:=copy_decoded_row left c rfl sep
  have tail:=execute_sequence _ _ _ _ _ _ _ em hd ef
  have stop:=halted_sequence cachedScale _ _ hf
  have αeq : (if left then c.registers 171207 else 1)=α := by
    change (if left then m.registers 171207 else 1)=_; rw [fac]
  have polepart (k : ℕ) (klo : 171225<k) (khi:k<171228) : f.registers k=h.registers k :=
    (reals k (by omega) (by omega)).trans (mr k (by omega) (by omega) (by omega))
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ eh hh tail,halted_sequence _ _ _ stop,?_,?_,?_,?_⟩
  · rw [cw] at vc
    change u≤50+11*(Nat.clog 2 (orig.val+1)+Nat.clog 2 (b+1)) at cost
    omega
  · intro j hj
    change NLAPolynomialDegree.readComplex f.memory dst j=_
    simpa only [cp,ci,cw,cd,cm,αeq,src] using words j (by simpa only [cw] using hj)
  · intro j hj
    exact (frame j (by rwa [cd,cw])).trans (congrFun cm j)
  · change (⟨f.registers 171226,f.registers 171227⟩:ℂ)=_
    rw [polepart 171226 (by decide) (by decide),polepart 171227 (by decide) (by decide)]
    exact pole
end NLARootBatch.ReferenceTransport
end
