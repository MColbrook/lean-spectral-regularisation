module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetMoveMomentSourceWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
theorem three_halted_runs {x y z:Program}{a b c d:MachineState}{u v e:ℕ}
    (first:execute x u a=some b)(hb:Halted x b)
    (second:execute y v {b with pc:=0}=some c)(hc:Halted y c)
    (third:execute z e {c with pc:=0}=some d)(hd:Halted z d):
    ∃out,execute (sequenceProgram x (sequenceProgram y z)) (u+1+(v+1+e)) a=some out ∧
      Halted (sequenceProgram x (sequenceProgram y z)) out ∧ out.memory=d.memory ∧
      out.indices=d.indices ∧ out.registers=d.registers:=by
  have two:=execute_sequence y z {b with pc:=0} c d v e second hc third
  have hh:=halted_sequence y z d hd
  exact ⟨_,execute_sequence x (sequenceProgram y z) a b _ u (v+1+e) first hb two,halted_sequence _ _ _ hh,rfl,rfl,rfl⟩
end NLARootBatch.LocalTarget
end
