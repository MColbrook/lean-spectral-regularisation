module

public import SpectralRegularisation.Implementation.FastL1RecordCompareStepsWork

@[expose] public section

/-! Actual lexicographic record comparison in at most fifteen ticks.
The relation is Mathlib's existing lexicographic order, including all ties. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordCompare
open DeterministicSpectralRegularisation NLAFastL1Record
  NLAFastL1RecordMergeMachine NLAFastL1RecordCompareSteps

def leftRow (s : MachineState) : Record:=readRecord s.memory (s.indices 114330) 0

def rightRow (s : MachineState) : Record:=readRecord s.memory (s.indices 114331) 0

theorem record_lt_iff (a b : Record) : a<b ↔ key a<key b ∨ key a=key b ∧
    (label a<label b ∨ label a=label b ∧ payload a<payload b) := by
  rw [Prod.Lex.lt_iff,Prod.Lex.lt_iff]
  rfl

theorem left_le_iff (s : MachineState) : leftRow s ≤ rightRow s ↔
    s.memory (s.indices 114330)<s.memory (s.indices 114331) ∨
    s.memory (s.indices 114330)=s.memory (s.indices 114331) ∧
      (s.memory (s.indices 114330+1)<s.memory (s.indices 114331+1) ∨
        s.memory (s.indices 114330+1)=s.memory (s.indices 114331+1) ∧
          s.memory (s.indices 114330+2) ≤ s.memory (s.indices 114331+2)) := by
  simpa only [leftRow,rightRow,read_key,read_label,read_payload,Nat.mul_zero,Nat.add_zero] using
    NLAFastL1Record.le_iff (leftRow s) (rightRow s)

theorem right_lt_iff (s : MachineState) : rightRow s<leftRow s ↔
    s.memory (s.indices 114331)<s.memory (s.indices 114330) ∨
    s.memory (s.indices 114331)=s.memory (s.indices 114330) ∧
      (s.memory (s.indices 114331+1)<s.memory (s.indices 114330+1) ∨
        s.memory (s.indices 114331+1)=s.memory (s.indices 114330+1) ∧
          s.memory (s.indices 114331+2)<s.memory (s.indices 114330+2)) := by
  simpa only [leftRow,rightRow,read_key,read_label,read_payload,Nat.mul_zero,Nat.add_zero] using
    record_lt_iff (rightRow s) (leftRow s)

theorem left_correct (s : MachineState) (hp : s.pc=15) (ho : s.indices 114337=1)
    (h : leftRow s ≤ rightRow s) :
    ∃ ticks final,execute mergeProgram ticks s=some final ∧ ticks ≤ 15 ∧
      final.pc=30 ∧ Frame s final := by
  rcases (left_le_iff s).mp h with hKey|⟨hKey,hRest⟩
  · exact ⟨4,{loadedKeys s with pc:=30},key_left_execute s hp hKey,by decide,rfl,(keys_frame s).pc 30⟩
  · let first : MachineState:={loadedKeys s with pc:=19}
    have heKey : execute mergeProgram 4 s=some first:=key_equal_execute s hp hKey
    have hFirst : Frame s first:=(keys_frame s).pc 19
    have hoFirst : first.indices 114337=1:=ho
    rcases hRest with hLabel|⟨hLabel,hPayload⟩
    · have heLabel:=label_left_execute first rfl hoFirst hLabel
      refine ⟨10,{loadedLabels first with pc:=30},?_,by decide,rfl,
        hFirst.trans ((labels_frame first).pc 30)⟩
      rw [show (10:ℕ)=4+6 by decide,execute_add,heKey,Option.bind_some]
      exact heLabel
    · let second : MachineState:={loadedLabels first with pc:=25}
      have heLabel : execute mergeProgram 6 first=some second:=label_equal_execute first rfl hoFirst hLabel
      have hSecond : Frame s second:=hFirst.trans ((labels_frame first).pc 25)
      have hoSecond : second.indices 114337=1:=by
        simpa [second,first,loadedLabels,loadedKeys] using ho
      have hPay : second.memory (second.indices 114340+1) ≤ second.memory (second.indices 114341+1) := by
        simpa [second,first,loadedLabels,loadedKeys,Nat.add_assoc] using hPayload
      have hePay:=payload_left_execute second rfl hoSecond hPay
      refine ⟨15,{loadedPayloads second with pc:=30},?_,by decide,rfl,
        hSecond.trans ((payloads_frame second).pc 30)⟩
      rw [show (15:ℕ)=4+(6+5) by decide,execute_add,heKey,Option.bind_some,
        execute_add,heLabel,Option.bind_some]
      exact hePay

theorem right_correct (s : MachineState) (hp : s.pc=15) (ho : s.indices 114337=1)
    (h : ¬leftRow s ≤ rightRow s) :
    ∃ ticks final,execute mergeProgram ticks s=some final ∧ ticks ≤ 15 ∧
      final.pc=32 ∧ Frame s final := by
  have hLt : rightRow s<leftRow s:=lt_of_not_ge h
  rcases (right_lt_iff s).mp hLt with hKey|⟨hKey,hRest⟩
  · exact ⟨3,{loadedKeys s with pc:=32},key_right_execute s hp hKey,by decide,rfl,(keys_frame s).pc 32⟩
  · let first : MachineState:={loadedKeys s with pc:=19}
    have heKey : execute mergeProgram 4 s=some first:=key_equal_execute s hp hKey.symm
    have hFirst : Frame s first:=(keys_frame s).pc 19
    have hoFirst : first.indices 114337=1:=ho
    rcases hRest with hLabel|⟨hLabel,hPayload⟩
    · have heLabel:=label_right_execute first rfl hoFirst hLabel
      refine ⟨9,{loadedLabels first with pc:=32},?_,by decide,rfl,
        hFirst.trans ((labels_frame first).pc 32)⟩
      rw [show (9:ℕ)=4+5 by decide,execute_add,heKey,Option.bind_some]
      exact heLabel
    · let second : MachineState:={loadedLabels first with pc:=25}
      have heLabel : execute mergeProgram 6 first=some second:=label_equal_execute first rfl hoFirst hLabel.symm
      have hSecond : Frame s second:=hFirst.trans ((labels_frame first).pc 25)
      have hoSecond : second.indices 114337=1:=by
        simpa [second,first,loadedLabels,loadedKeys] using ho
      have hPay : second.memory (second.indices 114341+1)<second.memory (second.indices 114340+1) := by
        simpa [second,first,loadedLabels,loadedKeys,Nat.add_assoc] using hPayload
      have hePay:=payload_right_execute second rfl hoSecond hPay
      refine ⟨15,{loadedPayloads second with pc:=32},?_,by decide,rfl,
        hSecond.trans ((payloads_frame second).pc 32)⟩
      rw [show (15:ℕ)=4+(6+5) by decide,execute_add,heKey,Option.bind_some,
        execute_add,heLabel,Option.bind_some]
      exact hePay

theorem comparison_correct (s : MachineState) (hp : s.pc=15) (ho : s.indices 114337=1) :
    ∃ ticks final,execute mergeProgram ticks s=some final ∧ ticks ≤ 15 ∧
      final.pc=(if leftRow s ≤ rightRow s then 30 else 32) ∧ Frame s final := by
  by_cases h : leftRow s ≤ rightRow s
  · simpa only [if_pos h] using left_correct s hp ho h
  · simpa only [if_neg h] using right_correct s hp ho h

end NLAFastL1RecordCompare
end
