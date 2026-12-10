module

public import SpectralRegularisation.Implementation.RootPairScalingPrimitiveWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPairScaling
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def prefixProgram : Program := sequenceProgram (absProgram 0 5) (sequenceProgram (absProgram 1 6) (sequenceProgram (absProgram 2 7) (sequenceProgram (absProgram 3 8) (sequenceProgram (maxProgram 5 6 4) (sequenceProgram (maxProgram 7 8 11) ((maxProgram 4 11 4)))))))

def prefixState (s : MachineState) : MachineState :=
  let s1:=absState 0 5 s
  let s2:=absState 1 6 {s1 with pc:=0}
  let s3:=absState 2 7 {s2 with pc:=0}
  let s4:=absState 3 8 {s3 with pc:=0}
  let s5:=maxState 5 6 4 {s4 with pc:=0}
  let s6:=maxState 7 8 11 {s5 with pc:=0}
  let s7:=maxState 4 11 4 {s6 with pc:=0}
  relocateState (absProgram 0 5).length (relocateState (absProgram 1 6).length (relocateState (absProgram 2 7).length (relocateState (absProgram 3 8).length (relocateState (maxProgram 5 6 4).length (relocateState (maxProgram 7 8 11).length (s7))))))

theorem prefixProgram_execute (s : MachineState) (hpc : s.pc=0) :
    execute prefixProgram 24 s=some (prefixState s) ∧ Halted prefixProgram (prefixState s) := by
  let s1:=absState 0 5 s
  obtain ⟨hr1,hh1⟩ := absProgram_execute 0 5 (by decide) (by decide) s hpc
  let s2:=absState 1 6 {s1 with pc:=0}
  obtain ⟨hr2,hh2⟩ := absProgram_execute 1 6 (by decide) (by decide) {s1 with pc:=0} rfl
  let s3:=absState 2 7 {s2 with pc:=0}
  obtain ⟨hr3,hh3⟩ := absProgram_execute 2 7 (by decide) (by decide) {s2 with pc:=0} rfl
  let s4:=absState 3 8 {s3 with pc:=0}
  obtain ⟨hr4,hh4⟩ := absProgram_execute 3 8 (by decide) (by decide) {s3 with pc:=0} rfl
  let s5:=maxState 5 6 4 {s4 with pc:=0}
  obtain ⟨hr5,hh5⟩ := maxProgram_execute 5 6 4 {s4 with pc:=0} rfl
  let s6:=maxState 7 8 11 {s5 with pc:=0}
  obtain ⟨hr6,hh6⟩ := maxProgram_execute 7 8 11 {s5 with pc:=0} rfl
  let s7:=maxState 4 11 4 {s6 with pc:=0}
  obtain ⟨hr7,hh7⟩ := maxProgram_execute 4 11 4 {s6 with pc:=0} rfl
  have he6:=execute_sequence (maxProgram 7 8 11) ((maxProgram 4 11 4)) {s5 with pc:=0} s6 (s7) 2 2 hr6 hh6 hr7
  have ht6:=halted_sequence (maxProgram 7 8 11) ((maxProgram 4 11 4)) (s7) hh7
  have he5:=execute_sequence (maxProgram 5 6 4) (sequenceProgram (maxProgram 7 8 11) ((maxProgram 4 11 4))) {s4 with pc:=0} s5 (relocateState (maxProgram 7 8 11).length (s7)) 2 5 hr5 hh5 he6
  have ht5:=halted_sequence (maxProgram 5 6 4) (sequenceProgram (maxProgram 7 8 11) ((maxProgram 4 11 4))) (relocateState (maxProgram 7 8 11).length (s7)) ht6
  have he4:=execute_sequence (absProgram 3 8) (sequenceProgram (maxProgram 5 6 4) (sequenceProgram (maxProgram 7 8 11) ((maxProgram 4 11 4)))) {s3 with pc:=0} s4 (relocateState (maxProgram 5 6 4).length (relocateState (maxProgram 7 8 11).length (s7))) 3 8 hr4 hh4 he5
  have ht4:=halted_sequence (absProgram 3 8) (sequenceProgram (maxProgram 5 6 4) (sequenceProgram (maxProgram 7 8 11) ((maxProgram 4 11 4)))) (relocateState (maxProgram 5 6 4).length (relocateState (maxProgram 7 8 11).length (s7))) ht5
  have he3:=execute_sequence (absProgram 2 7) (sequenceProgram (absProgram 3 8) (sequenceProgram (maxProgram 5 6 4) (sequenceProgram (maxProgram 7 8 11) ((maxProgram 4 11 4))))) {s2 with pc:=0} s3 (relocateState (absProgram 3 8).length (relocateState (maxProgram 5 6 4).length (relocateState (maxProgram 7 8 11).length (s7)))) 3 12 hr3 hh3 he4
  have ht3:=halted_sequence (absProgram 2 7) (sequenceProgram (absProgram 3 8) (sequenceProgram (maxProgram 5 6 4) (sequenceProgram (maxProgram 7 8 11) ((maxProgram 4 11 4))))) (relocateState (absProgram 3 8).length (relocateState (maxProgram 5 6 4).length (relocateState (maxProgram 7 8 11).length (s7)))) ht4
  have he2:=execute_sequence (absProgram 1 6) (sequenceProgram (absProgram 2 7) (sequenceProgram (absProgram 3 8) (sequenceProgram (maxProgram 5 6 4) (sequenceProgram (maxProgram 7 8 11) ((maxProgram 4 11 4)))))) {s1 with pc:=0} s2 (relocateState (absProgram 2 7).length (relocateState (absProgram 3 8).length (relocateState (maxProgram 5 6 4).length (relocateState (maxProgram 7 8 11).length (s7))))) 3 16 hr2 hh2 he3
  have ht2:=halted_sequence (absProgram 1 6) (sequenceProgram (absProgram 2 7) (sequenceProgram (absProgram 3 8) (sequenceProgram (maxProgram 5 6 4) (sequenceProgram (maxProgram 7 8 11) ((maxProgram 4 11 4)))))) (relocateState (absProgram 2 7).length (relocateState (absProgram 3 8).length (relocateState (maxProgram 5 6 4).length (relocateState (maxProgram 7 8 11).length (s7))))) ht3
  have he1:=execute_sequence (absProgram 0 5) (sequenceProgram (absProgram 1 6) (sequenceProgram (absProgram 2 7) (sequenceProgram (absProgram 3 8) (sequenceProgram (maxProgram 5 6 4) (sequenceProgram (maxProgram 7 8 11) ((maxProgram 4 11 4))))))) s s1 (relocateState (absProgram 1 6).length (relocateState (absProgram 2 7).length (relocateState (absProgram 3 8).length (relocateState (maxProgram 5 6 4).length (relocateState (maxProgram 7 8 11).length (s7)))))) 3 20 hr1 hh1 he2
  have ht1:=halted_sequence (absProgram 0 5) (sequenceProgram (absProgram 1 6) (sequenceProgram (absProgram 2 7) (sequenceProgram (absProgram 3 8) (sequenceProgram (maxProgram 5 6 4) (sequenceProgram (maxProgram 7 8 11) ((maxProgram 4 11 4))))))) (relocateState (absProgram 1 6).length (relocateState (absProgram 2 7).length (relocateState (absProgram 3 8).length (relocateState (maxProgram 5 6 4).length (relocateState (maxProgram 7 8 11).length (s7)))))) ht2
  exact ⟨he1,ht1⟩

end NLARootPairScaling
end
