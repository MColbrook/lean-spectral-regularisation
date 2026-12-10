module

public import SpectralRegularisation

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorProjectionProgram
open DeterministicSpectralRegularisation

/-- Raw Nat86000=count,86001=u,86002=immutable reference,86003=residual.
Only the residual vector is written. The zero-denominator branch performs no division. -/
def projectionProgram : Program := [
  .indexLiteral 86104 0 1,.indexLiteral 86105 1 2,.indexLiteral 86100 0 3,
  .indexAdd 86101 86001 86104 4,.indexAdd 86102 86002 86104 5,
  .literal 90 0 6,.literal 91 0 7,.literal 92 0 8,.literal 104 0 9,
  .indexBranchLT 86100 86000 10 31,
  .read 93 86101 11,.indexAdd 86101 86101 86105 12,.read 94 86101 13,
  .read 95 86102 14,.indexAdd 86102 86102 86105 15,.read 96 86102 16,
  .mul 97 93 95 17,.mul 98 94 96 18,.add 97 97 98 19,.add 90 90 97 20,
  .mul 97 93 96 21,.mul 98 94 95 22,.sub 97 97 98 23,.add 91 91 97 24,
  .mul 97 93 93 25,.mul 98 94 94 26,.add 97 97 98 27,.add 92 92 97 28,
  .indexAdd 86101 86101 86105 29,.indexAdd 86102 86102 86105 30,
  .indexAdd 86100 86100 86105 9,
  .branchLT 104 92 32 35,.div 90 90 92 33,.div 91 91 92 34,.copy 0 0 37,
  .literal 90 0 36,.literal 91 0 37,
  .indexLiteral 86100 0 38,.indexAdd 86101 86001 86104 39,.indexAdd 86103 86003 86104 40,
  .indexBranchLT 86100 86000 41 62,
  .read 93 86101 42,.indexAdd 86101 86101 86105 43,.read 94 86101 44,
  .read 95 86103 45,.indexAdd 86103 86103 86105 46,.read 96 86103 47,
  .mul 97 90 93 48,.mul 98 91 94 49,.sub 97 97 98 50,.sub 95 95 97 51,
  .mul 97 90 94 52,.mul 98 91 93 53,.add 97 97 98 54,.sub 96 96 97 55,
  .indexSub 86103 86103 86105 56,.write 86103 95 57,
  .indexAdd 86103 86103 86105 58,.write 86103 96 59,
  .indexAdd 86103 86103 86105 60,.indexAdd 86101 86101 86105 61,
  .indexAdd 86100 86100 86105 40,.halt]

def dotSetupState (s : MachineState) : MachineState :=
  {s with
    pc := 9
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 86104 0) 86105 1) 86100 0)
      86101 (s.indices 86001)) 86102 (s.indices 86002)
    registers := Function.update (Function.update (Function.update
      (Function.update s.registers 90 0) 91 0) 92 0) 104 0}

def dotRoundState (s : MachineState) : MachineState :=
  let ur := s.memory (s.indices 86101)
  let ui := s.memory (s.indices 86101+1)
  let fr := s.memory (s.indices 86102)
  let fi := s.memory (s.indices 86102+1)
  let r := Function.update (Function.update (Function.update (Function.update
    s.registers 93 ur) 94 ui) 95 fr) 96 fi
  let r := Function.update (Function.update r 97 (ur*fr)) 98 (ui*fi)
  let r := Function.update (Function.update r 97 (ur*fr+ui*fi)) 90 (s.registers 90+(ur*fr+ui*fi))
  let r := Function.update (Function.update r 97 (ur*fi)) 98 (ui*fr)
  let r := Function.update (Function.update r 97 (ur*fi-ui*fr)) 91 (s.registers 91+(ur*fi-ui*fr))
  let r := Function.update (Function.update r 97 (ur*ur)) 98 (ui*ui)
  let r := Function.update (Function.update r 97 (ur*ur+ui*ui)) 92 (s.registers 92+(ur*ur+ui*ui))
  {s with
    pc := 9
    indices := Function.update (Function.update (Function.update s.indices
      86101 (s.indices 86101+2)) 86102 (s.indices 86102+2)) 86100 (s.indices 86100+1)
    registers := r}

def quotientState (s : MachineState) : MachineState :=
  {s with
    pc := 37
    registers := Function.update (Function.update s.registers 90 (s.registers 90/s.registers 92))
      91 (s.registers 91/s.registers 92)}

def axpySetupState (s : MachineState) : MachineState :=
  {s with
    pc := 40
    indices := Function.update (Function.update (Function.update s.indices 86100 0)
      86101 (s.indices 86001)) 86103 (s.indices 86003)}

def axpyRoundState (s : MachineState) : MachineState :=
  let ur := s.memory (s.indices 86101)
  let ui := s.memory (s.indices 86101+1)
  let vr := s.memory (s.indices 86103)
  let vi := s.memory (s.indices 86103+1)
  let ar := s.registers 90
  let ai := s.registers 91
  let r := Function.update (Function.update (Function.update (Function.update
    s.registers 93 ur) 94 ui) 95 vr) 96 vi
  let r := Function.update (Function.update r 97 (ar*ur)) 98 (ai*ui)
  let r := Function.update (Function.update r 97 (ar*ur-ai*ui)) 95 (vr-(ar*ur-ai*ui))
  let r := Function.update (Function.update r 97 (ar*ui)) 98 (ai*ur)
  let r := Function.update (Function.update r 97 (ar*ui+ai*ur)) 96 (vi-(ar*ui+ai*ur))
  {s with
    pc := 40
    indices := Function.update (Function.update (Function.update s.indices
      86101 (s.indices 86101+2)) 86103 (s.indices 86103+2)) 86100 (s.indices 86100+1)
    registers := r
    memory := Function.update (Function.update s.memory (s.indices 86103)
      (vr-(ar*ur-ai*ui))) (s.indices 86103+1) (vi-(ar*ui+ai*ur))}

theorem projectionProgram_length : projectionProgram.length = 63 := rfl

end NLAVectorProjectionProgram
end
