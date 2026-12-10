module

public import SpectralRegularisation.Implementation.RootBatchRawCofactorScaleWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularProductRootWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLAOrdinaryRectangularProductProgram NLAOrdinaryRectangularProductRoot NLAOrdinaryRectangularProductWords

/-- The first thin-rank rows of the padded rank-by-rank factor are the
true H_J rows. Calling the existing checked square-times-column kernel pays
quadratic work per occupied group. -/
def transformArgs (left : Bool) : List Assignment := [.literal 132670 0,.literal 132671 2,
  .mul 132672 143010 143000,.mul 132673 132671 132672,.add 132756 (selectedPanel left) 132673,
  .literal 132757 1,.add 132755 143000 132670,.add 47000 143000 132670,.literal 47001 1,
  .add 47002 132780 132670,.add 47003 132756 132670,.add 47004 31 132670]
def transformFinish : List Assignment := [.literal 132670 0,.literal 132674 1,.add 132711 15 132670,
  .add 132712 15 132674,.literal 132704 2,.add 31 16 132670]
def groupTransform (left : Bool) := sequenceProgram (program (transformArgs left)) (sequenceProgram matrixProgram (program transformFinish))

def transformedCoeff (a : MachineState) (left : Bool) (i : ℕ) : ℂ :=
  ∑ j∈Finset.range (a.indices 143000),NLAPolynomialDegree.readComplex a.memory (a.indices 132780) (i*a.indices 143000+j)*
    NLAPolynomialDegree.readComplex a.memory (compactRowBase a left) j

theorem form_thin_coordinates (left : Bool) (a : MachineState) (pc : a.pc=0)
    (matrixSpan : a.indices 132780+2*a.indices 143000*a.indices 143000≤a.indices 31)
    (vectorSpan : compactRowBase a left+2*a.indices 143000≤a.indices 31) :
    ∃ t f,execute (groupTransform left) t a=some f ∧ Halted (groupTransform left) f ∧
      t≤18*a.indices 143000^2+32*a.indices 143000+39 ∧
      f.indices 132711=a.indices 31 ∧ f.indices 132712=a.indices 31+1 ∧ f.indices 132704=2 ∧
      f.indices 132756=compactRowBase a left ∧ f.indices 132757=1 ∧ f.indices 132755=a.indices 143000 ∧
      f.indices 31=a.indices 31+2*a.indices 143000 ∧
      (∀ i<a.indices 143000,NLAPolynomialDegree.readComplex f.memory (f.indices 132711) i=transformedCoeff a left i) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) := by
  obtain ⟨pre,hp,_⟩:=program_correct (transformArgs left) a pc
  let c:={run (transformArgs left) a with pc:=0}
  have inputs : c.indices 47000=a.indices 143000 ∧ c.indices 47001=1 ∧ c.indices 47002=a.indices 132780 ∧
      c.indices 47003=compactRowBase a left ∧ c.indices 47004=a.indices 31 ∧
      c.indices 132756=compactRowBase a left ∧ c.indices 132757=1 ∧ c.indices 132755=a.indices 143000:=by
    cases left <;> simp [c,transformArgs,run,applyAssignment,destination,value,compactRowBase,selectedPanel]
  obtain ⟨k,n,K,L,B,S,J,W⟩:=inputs
  obtain ⟨f,ex,done,_,_,_,first,after,_,words,keep,ix,_⟩:=matrixProgram_correct 1 (a.indices 143000) _ _ _ c rfl
    k n K L B matrixSpan (by simpa using vectorSpan)
  let g:={f with pc:=0}
  obtain ⟨tail,ht,_⟩:=program_correct transformFinish g rfl
  let last:=run transformFinish g
  have ports : last.indices 132711=a.indices 31 ∧ last.indices 132712=a.indices 31+1 ∧ last.indices 132704=2 ∧
      last.indices 132756=compactRowBase a left ∧ last.indices 132757=1 ∧ last.indices 132755=a.indices 143000 ∧
      last.indices 31=a.indices 31+2*a.indices 143000:=by
    simp [last,g,run,transformFinish,applyAssignment,destination,value,first,after,
      ix 132756 (by decide),ix 132757 (by decide),ix 132755 (by decide),S,J,W]
  obtain ⟨out,imag,step,raw,single,width,front⟩:=ports
  have mid:=execute_sequence _ _ _ _ _ _ _ ex done tail
  have hm:=halted_sequence matrixProgram (program transformFinish) _ ht
  have cm : c.memory=a.memory:=run_memory _ _
  have lm : last.memory=f.memory:=run_memory _ _
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre hp mid,halted_sequence _ _ _ hm,?_,out,imag,step,raw,single,width,front,?_,?_⟩
  · change 12+1+(clock 1 (a.indices 143000)+1+6)≤_
    unfold clock;ring_nf;exact le_rfl
  · intro i hi
    change NLAPolynomialDegree.readComplex last.memory (last.indices 132711) i=_
    rw [out,lm]
    have v:=words i hi 0 (by decide)
    simpa only [Nat.mul_one,Nat.add_zero,entryValue,cm,transformedCoeff] using v
  · intro x hx;exact (congrFun lm x).trans ((keep x (Or.inl hx)).trans (congrFun cm x))
end NLARootBatch.Packed
end
