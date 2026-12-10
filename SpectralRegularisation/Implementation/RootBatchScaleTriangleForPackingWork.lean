module

public import SpectralRegularisation.Implementation.RootBatchRawCofactorScaleWork
public import SpectralRegularisation.Implementation.RootBatchComplexMatrixTablesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAVectorRawScale NLAComplexPolynomialScale

def prepareTriangleScale : List Assignment:=[.literal 132698 0,.literal 132699 2,.add 15 133025 132698,
  .add 16 133026 132698,.add 132854 133025 132698,.add 132852 133021 132698,.add 132853 133022 132698,
  .mul 132697 132699 133026,.add 31 133025 132697]
def quarterWords : Program:=[.literal 8 4 1,.literal 9 0 2,.halt]
def withQuarter (s : MachineState) : MachineState:={s with pc:=2,registers:=Function.update (Function.update s.registers 8 4) 9 0}
def scaleTriangle :=sequenceProgram (program prepareTriangleScale) (sequenceProgram quarterWords scaleProgram)

theorem scale_triangle_for_packing (a : MachineState) (pc : a.pc=0) :
    ∃ f,execute scaleTriangle (18*a.indices 133026+20) a=some f ∧ Halted scaleTriangle f ∧
      f.indices 132854=a.indices 133025 ∧ f.indices 132852=a.indices 133021 ∧ f.indices 132853=a.indices 133022 ∧
      f.indices 31=a.indices 133025+2*a.indices 133026 ∧
      (∀ j<a.indices 133026,NLAPolynomialDegree.readComplex f.memory (f.indices 132854) j=
        NLAPolynomialDegree.readComplex a.memory (a.indices 133025) j/4) ∧
      (∀ x,x<a.indices 133025 ∨ a.indices 133025+2*a.indices 133026≤x → f.memory x=a.memory x) :=by
  obtain ⟨setup,hp,_⟩:=NLANaturalIndexCode.program_correct prepareTriangleScale a pc
  let c:={run prepareTriangleScale a with pc:=0}
  have words : execute quarterWords 2 c=some (withQuarter c):=by simp [execute,step,quarterWords,withQuarter,c]
  have hw : Halted quarterWords (withQuarter c):=rfl
  let g:={withQuarter c with pc:=0}
  have cfg : g.indices 15=a.indices 133025 ∧ g.indices 16=a.indices 133026 ∧
      g.indices 132854=a.indices 133025 ∧ g.indices 132852=a.indices 133021 ∧
      g.indices 132853=a.indices 133022 ∧ g.indices 31=a.indices 133025+2*a.indices 133026:=by
    simp [g,c,withQuarter,prepareTriangleScale,run,applyAssignment,destination,value]
  obtain ⟨src,sz,ptr,d,m,top⟩:=cfg
  have mem : g.memory=a.memory:=run_memory _ _
  have four : NLAPolynomialDegree.leadingValue g=4:=by apply Complex.ext <;> simp [g,withQuarter,NLAPolynomialDegree.leadingValue]
  obtain ⟨f,go,hh,_,res⟩:=NLAVectorRawScale.scaleProgram_correct _ _ _ g rfl src sz four (Or.inr (by norm_num))
  have mid:=execute_sequence _ _ _ _ _ _ _ words hw go
  have endm:=halted_sequence quarterWords scaleProgram _ hh
  have total:=execute_sequence _ _ _ _ _ _ _ setup hp mid
  have time : prepareTriangleScale.length+1+(2+1+(18*a.indices 133026+7))=18*a.indices 133026+20:=by
    change 9+1+(2+1+_)=_;omega
  rw [time] at total
  have fp : f.indices 132854=a.indices 133025:=(res.indices _ (by decide)).trans ptr
  refine ⟨_,total,halted_sequence _ _ _ endm,fp,(res.indices _ (by decide)).trans d,
    (res.indices _ (by decide)).trans m,(res.indices _ (by decide)).trans top,?_,?_⟩
  · intro j hj;change NLAPolynomialDegree.readComplex f.memory (f.indices 132854) j=_;rw [fp];simpa only [mem] using res.words j hj
  · intro x hx;exact (res.memory x hx).trans (congrFun mem x)
end NLARootBatch.Packed
end
