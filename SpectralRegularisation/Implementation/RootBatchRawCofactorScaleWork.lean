module

public import SpectralRegularisation.Implementation.VectorRawScaleWork
public import SpectralRegularisation.Implementation.RootBatchMatchedPhysicalScaleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAVectorRawScale NLAComplexPolynomialScale

def selectedPanel (left : Bool) : ℕ:=if left then 130858 else 130857
def compactRowBase (a : MachineState) (left : Bool) :=
  a.indices (selectedPanel left)+2*(a.indices 143010*a.indices 143000)
def compactScaleArgs (left : Bool) : List Assignment := [.literal 132670 0,.literal 132671 2,
  .mul 132672 143010 143000,.mul 132673 132671 132672,.add 15 (selectedPanel left) 132673,.add 16 143000 132670]
def compactScalarWords : Program := [.copy 8 132605 1,.literal 9 0 2,.halt]
def withScaleWords (a : MachineState) : MachineState :=
  {a with pc:=2,registers:=Function.update (Function.update a.registers 8 (a.registers 132605)) 9 0}
def compactScaleProgram (left : Bool) := sequenceProgram (program (compactScaleArgs left)) (sequenceProgram compactScalarWords scaleProgram)

theorem scale_compact_row (left : Bool) (a : MachineState) (pc : a.pc=0) (positive : 0<a.registers 132605) :
    ∃ f,execute (compactScaleProgram left) (18*a.indices 143000+17) a=some f ∧ Halted (compactScaleProgram left) f ∧
      (∀ j<a.indices 143000,NLAPolynomialDegree.readComplex f.memory (compactRowBase a left) j=
        NLAPolynomialDegree.readComplex a.memory (compactRowBase a left) j/(a.registers 132605:ℂ)) ∧
      (∀ x,x<compactRowBase a left ∨ compactRowBase a left+2*a.indices 143000≤x → f.memory x=a.memory x) ∧
      (∀ q : ℕ, 132700 ≤ q → f.indices q=a.indices q) ∧ f.registers 132605=a.registers 132605 := by
  obtain ⟨prep,hp,_⟩:=program_correct (compactScaleArgs left) a pc
  let b:={run (compactScaleArgs left) a with pc:=0}
  have rr : execute compactScalarWords 2 b=some (withScaleWords b):=by simp [execute,step,compactScalarWords,withScaleWords,b]
  have rh : Halted compactScalarWords (withScaleWords b):=rfl
  let c:={withScaleWords b with pc:=0}
  have base : c.indices 15=compactRowBase a left:=by
    cases left <;> simp [c,withScaleWords,b,run,compactScaleArgs,applyAssignment,destination,value,compactRowBase,selectedPanel]
  have count : c.indices 16=a.indices 143000:=by
    simp [c,withScaleWords,b,run,compactScaleArgs,applyAssignment,destination,value]
  have ca : c.memory=a.memory:=run_memory _ _
  have scalar : NLAPolynomialDegree.leadingValue c=(a.registers 132605 : ℂ):=by
    apply Complex.ext <;> simp [NLAPolynomialDegree.leadingValue,c,withScaleWords,b,run,compactScaleArgs,applyAssignment]
  have nz : (a.registers 132605 : ℂ)≠0:=by exact_mod_cast positive.ne'
  obtain ⟨f,exec,halt,_,spec⟩:=NLAVectorRawScale.scaleProgram_correct _ _ _ c rfl base count scalar (Or.inr nz)
  have mid:=execute_sequence _ _ _ _ _ _ _ rr rh exec
  have hm:=halted_sequence compactScalarWords scaleProgram _ halt
  have all:=execute_sequence _ _ _ _ _ _ _ prep hp mid
  have steps : (compactScaleArgs left).length+1+(2+1+(18*a.indices 143000+7))=18*a.indices 143000+17:=by
    change 6+1+_= _;omega
  rw [steps] at all
  refine ⟨_,all,halted_sequence _ _ _ hm,?_,?_,?_,?_⟩
  · intro j hj;change NLAPolynomialDegree.readComplex f.memory _ j=_
    simpa only [ca] using spec.words j hj
  · intro x hx;exact (spec.memory x hx).trans (congrFun ca x)
  · intro q h;change f.indices q=a.indices q;rw [spec.indices q (by omega)]
    simp [c,withScaleWords,b,run,compactScaleArgs,applyAssignment,destination,value,
      Function.update_of_ne (show q≠16 by omega),Function.update_of_ne (show q≠15 by omega),
      Function.update_of_ne (show q≠132673 by omega),Function.update_of_ne (show q≠132672 by omega),
      Function.update_of_ne (show q≠132671 by omega),Function.update_of_ne (show q≠132670 by omega)]
  · change f.registers 132605=a.registers 132605;rw [spec.registers _ (by decide)]
    simp [c,withScaleWords,b,run,compactScaleArgs,applyAssignment]
end NLARootBatch.Packed
end
