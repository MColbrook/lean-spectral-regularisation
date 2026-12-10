module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedConditionedPackWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorPackScalarsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorGroupBudgetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed
  NLARootBatch.PrecisionGroups NLABalancedRecoveryStageSequence

def packNumeratorProgram (left : Bool) := sequenceProgram (rawNumeratorPackingArgs left) factorAndPack

/-- A real and imaginary packed table and an ordinary exact thin factor
for this original group. The unquantized numerator panel and poles stay
resident, for the exceptional row of the target computation. -/
structure FactoredNumerator {n r l : ℕ} (left : Bool) (D : SourceData n r l) (levels : Fin n→ℕ)
    (start count matrix poles bits thinRank : ℕ) (U : ℕ→ℕ→ℂ) (source f : MachineState) : Prop where
  raw : NumeratorRows left D levels start count matrix poles f.memory
  size : f.indices 132852=count
  rank : f.indices 132853=thinRank
  width : f.indices 143000=numeratorWidth left r l
  source_ptr : f.indices 132754=matrix
  pole_ptr : f.indices 132751=poles
  small : thinRank≤min count (numeratorWidth left r l)
  left_span : f.indices 132854+2*(count*thinRank)≤f.indices 31
  thin_span : f.indices 132780+2*numeratorWidth left r l*numeratorWidth left r l≤f.indices 31
  exceptional_span : matrix+2*(count*numeratorWidth left r l)≤f.indices 31
  pole_span : poles+2*count≤f.indices 31
  basis : ∀ i<count,∀ k<thinRank,NLAPolynomialDegree.readComplex f.memory (f.indices 132854) (i*thinRank+k)=U i k ∧ ‖U i k‖≤1
  factors : ∀ i<count,∀ j<numeratorWidth left r l,NLAPolynomialDegree.readComplex f.memory matrix (i*numeratorWidth left r l+j)=
    ∑ k∈Finset.range thinRank,U i k*NLAPolynomialDegree.readComplex f.memory (f.indices 132780) (k*numeratorWidth left r l+j)
  planes : ∀ part,Resident (26*bits) count thinRank (groupMantissa bits:ℤ)
    (fun i j=>meshInt (complexPlane part (U i j)) (groupMesh bits))
    (f.indices (planeColumn part)) (f.indices (planeBias part)) f.memory
  tables_live : ∀ part, f.indices (planeColumn part)+thinRank≤f.indices 31 ∧ f.indices (planeBias part)+count≤f.indices 31
  conditioned : storedCoefficientBound source f thinRank

theorem pack_genuine_numerator {n r l start count matrix poles b : ℕ} {D : SourceData n r l}
    (left : Bool) (levels : Fin n→ℕ) (s : MachineState) (pc : s.pc=0)
    (n1 : 1≤n) (budget : (2*n)^4≤2^b) (countWord : s.indices 133022=count) (rawBits : s.indices 132702=b)
    (width : s.indices (rowWidthPort left)=numeratorWidth left r l)
    (mat : s.indices 181230=matrix) (nodes : s.indices 181231=poles)
    (matrixRange : matrix+2*(count*numeratorWidth left r l)≤s.indices 31)
    (poleRange : poles+2*count≤s.indices 31) (rows : NumeratorRows left D levels start count matrix poles s.memory) :
    ∃ (t : ℕ) (a f : MachineState) (q : ℕ) (U : ℕ→ℕ→ℂ),
      execute (rawNumeratorPackingArgs left) (9*b+55) s=some a ∧ Halted (rawNumeratorPackingArgs left) a ∧
      execute (packNumeratorProgram left) t s=some f ∧ Halted (packNumeratorProgram left) f ∧
      FactoredNumerator left D levels start count matrix poles b q U a f ∧
      (∀ x, x<s.indices 31 → f.memory x=s.memory x) ∧
      t≤9*b+56+2200*(count+1)*(numeratorWidth left r l+1)^2+
        2*(count*q*(7*(26*b)+26)+4*count+q*(15*count+12)+34)+2 := by
  obtain ⟨a,ea,ha,sz,w,src,pole,top,bits,mesh,shift,radix,mem⟩:=raw_numerator_packing_args left s pc b rawBits
  let c:MachineState:={a with pc:=0}
  have d : c.indices 0=count:=sz.trans countWord
  have wd : c.indices 1=numeratorWidth left r l:=w.trans width
  have mc : c.indices 15=matrix:=src.trans mat
  have nc : c.indices 132751=poles:=pole.trans nodes
  have tc : c.indices 31=s.indices 31:=top
  have room : c.indices 15+2*(c.indices 0*c.indices 1)≤c.indices 31:=by rw [mc,d,wd,tc];exact matrixRange
  obtain ⟨t,g,q,U,eg,hg,cost,small,s0,rank,s1,op,plain,eq,planes,live,keep,grow,us,hs,pp,condition⟩:=
    physical_conditioned_factor_and_pack c rfl n b n1 budget bits mesh shift radix room
  let f:=relocateState (rawNumeratorPackingArgs left).length g
  have saved (x : ℕ) (h : x<s.indices 31) : f.memory x=s.memory x:=
    (keep x (tc ▸ h)).trans (congrFun mem x)
  have newtop : s.indices 31≤f.indices 31:=tc ▸ grow
  simp only [d,wd] at cost small plain eq planes live us hs
  refine ⟨_,a,f,q,U,ea,ha,execute_sequence _ _ _ _ _ _ _ ea ha eg,halted_sequence _ _ _ hg,
    ⟨rows.transport matrixRange poleRange saved,s0.trans d,rank,s1.trans wd,op.trans mc,pp.trans nc,small,us,hs,
      matrixRange.trans newtop,poleRange.trans newtop,plain,?_,planes,live,?_⟩,saved,by omega⟩
  · intro i hi j hj
    have value:=eq i hi j hj
    rw [mc] at value
    have e : (i+1)*numeratorWidth left r l≤count*numeratorWidth left r l:=Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul,one_mul] at e
    have same:=pair_preserved f.memory s.memory matrix (i*numeratorWidth left r l+j)
      (saved _ (by omega)) (saved _ (by omega))
    rw [same];apply Eq.trans _ value
    change _=NLAPolynomialDegree.readComplex a.memory matrix _
    rw [mem]
  · exact condition
end NLARootBatch.ReferenceTransport
end
