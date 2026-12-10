module

public import SpectralRegularisation.Implementation.OrdinaryComplexDotExecutionWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredOffPoleCellWork

@[expose] public section

/-! At the one possible tiny denominator in a group, evaluate the
original complex row against the target coefficients exactly. The
stored node subtraction and division follow the actual dot program. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLAOrdinaryComplexDotProgram NLAOrdinaryComplexDotInvariant NLAOrdinaryComplexDotExecution NLANodewiseQuotient

def exactQuotientArgs : List Assignment := [.literal 132510 0,.add 15 17 132510,.add 16 132501 132510,
  .add 17 132502 132510,.add 18 132503 132510]
def exactSelectedCoordinate := sequenceProgram dotProgram (sequenceProgram (program exactQuotientArgs) quotientProgram)

theorem exact_selected_coordinate (a : MachineState) (pc : a.pc=0)
    (z pole : ℂ) (node : complexWord a.memory (a.indices 132501)=z)
    (refnode : complexWord a.memory (a.indices 132502)=pole) (apart : z≠pole)
    (zs : a.indices 132501+2≤a.indices 17) (ps : a.indices 132502+2≤a.indices 17) :
    ∃ f,execute exactSelectedCoordinate (18*a.indices 0+45) a=some f ∧ Halted exactSelectedCoordinate f ∧
      complexWord f.memory (a.indices 132503)=prefixValue a (a.indices 0)/(z-pole) ∧
      (∀ x,x<a.indices 17 → x<a.indices 132503 → f.memory x=a.memory x) := by
  obtain ⟨b,ex,h,_,dot,mem,ix,_⟩:=dotProgram_correct a pc
  let prep:={b with pc:=0}
  let inter:=run exactQuotientArgs prep
  let c:={inter with pc:=0}
  obtain ⟨ee,hh,_⟩:=program_correct exactQuotientArgs prep rfl
  have ports : c.indices 15=a.indices 17 ∧ c.indices 16=a.indices 132501 ∧
      c.indices 17=a.indices 132502 ∧ c.indices 18=a.indices 132503:=by
    simp [c,inter,prep,run,exactQuotientArgs,applyAssignment,destination,value,ix 17 (by decide),
      ix 132501 (by decide),ix 132502 (by decide),ix 132503 (by decide)]
  obtain ⟨p15,p16,p17,p18⟩:=ports
  have cm : c.memory=b.memory:=run_memory _ _
  have located (j : ℕ) (lim : j+2≤a.indices 17) : complexWord c.memory j=complexWord a.memory j:=by
    rw [cm];apply Complex.ext
    · exact mem j (Or.inl (by omega))
    · exact mem (j+1) (Or.inl (by omega))
  have zr : complexWord c.memory (c.indices 16)=z:=by rw [p16];exact (located _ zs).trans node
  have pr : complexWord c.memory (c.indices 17)=pole:=by rw [p17];exact (located _ ps).trans refnode
  have numer : complexWord c.memory (c.indices 15)=prefixValue a (a.indices 0):=by
    rw [p15,cm]
    simpa only [complexWord,NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero] using dot
  obtain ⟨g,quot,stop,_,val,frame,_,_⟩:=quotientProgram_correct c rfl (by rw [zr,pr];exact apart)
  rw [p18,numer,zr,pr] at val
  have tail:=execute_sequence _ _ _ _ _ _ _ ee hh quot
  have htail:=halted_sequence (program exactQuotientArgs) quotientProgram g stop
  have all:=execute_sequence _ _ _ _ _ _ _ ex h tail
  refine ⟨_,?_,halted_sequence _ _ _ htail,val,?_⟩
  · have cost : 18*a.indices 0+12+1+(exactQuotientArgs.length+1+26)=18*a.indices 0+45:=by
      change 18*a.indices 0+12+1+(5+1+26)=_;omega
    simpa only [exactSelectedCoordinate,cost] using all
  · intro x first second
    exact (frame x (by rw [p18];omega) (by rw [p18];omega)).trans ((congrFun cm x).trans (mem x (Or.inl first)))
end NLARootBatch.Packed
end
