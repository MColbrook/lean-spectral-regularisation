module

public import SpectralRegularisation.Implementation.RootBatchReferenceTaylorOperandReadWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def loadTaylorData (target:Bool):Program:=sequenceProgram (program (if target then targetTaylorAddresses else sourceTaylorAddresses)) readTaylorPair

theorem load_taylor_data (target:Bool) (a:MachineState) (pc:a.pc=0):
    let addr:=if target then a.indices 190450 else a.indices 181231
    let node:=if target then a.indices 190453 else a.indices 190452
    let ptr:=if target then a.indices 184205 else a.indices 132854
    let arg:=if target then a.indices 190451*a.indices 180000+a.indices 190453
      else a.indices 190452*a.indices 132853+a.indices 190451
    ∃ f,execute (loadTaylorData target) 15 a=some f ∧ Halted (loadTaylorData target) f ∧
      pointAt f=NLAPolynomialDegree.readComplex a.memory addr node ∧ termAt f=NLAPolynomialDegree.readComplex a.memory ptr arg ∧
      f.memory=a.memory ∧ (∀ k,k∉[190455,190456,190457,190458] → f.indices k=a.indices k) ∧
      ∀ k,k∉[190401,190402,190410,190411] → f.registers k=a.registers k:=by
  intro addr node ptr arg
  let args:=if target then targetTaylorAddresses else sourceTaylorAddresses
  obtain ⟨prep,hp,_⟩:=program_correct args a pc
  let b:={run args a with pc:=0}
  have inputs:b.indices 190456=addr+2*node ∧ b.indices 190457=ptr+2*arg ∧ b.memory=a.memory ∧ b.registers=a.registers ∧
      ∀ k,k∉[190455,190456,190457] → b.indices k=a.indices k:=by
    cases target
    · exact source_taylor_addresses a
    · exact target_taylor_addresses a
  obtain ⟨p0,w0,mem,regs,ix⟩:=inputs
  obtain ⟨f,read,hr,x,c,fm,fi,fr⟩:=read_taylor_pair b rfl
  have pcnt:args.length=7:=by cases target <;> rfl
  have ex:=execute_sequence _ _ _ _ _ _ _ prep hp read
  change execute (loadTaylorData target) (args.length+1+7) a=_ at ex
  rw [pcnt] at ex
  refine ⟨_,ex,halted_sequence _ _ _ hr,?_,?_,fm.trans mem,?_,?_⟩
  · change pointAt f=_;rw [x,p0,mem];simp [NLAPolynomialDegree.readComplex]
  · change termAt f=_;rw [c,w0,mem];simp [NLAPolynomialDegree.readComplex]
  · intro k good
    have more:k∉[190455,190456,190457]:=by simp at *;tauto
    have low:k∉[190456,190457,190458]:=by simp at *;tauto
    exact (fi k low).trans (ix k more)
  · intro k good;exact (fr k good).trans (congrFun regs k)
end NLARootBatch.MomentGeometry
end
