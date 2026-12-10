module

public import SpectralRegularisation.Implementation.FastL1RecordTypeWork
public import SpectralRegularisation.Implementation.RealMergePassSetupWork

@[expose] public section

/-! Three-word record port of RealMergePassSetup (attributed existing control).
Charged argument preparation for one pair of merge-sort runs. Width,
length, original bases and offset are ordinary cached index words5000..4.
Both clipped ends are computed with index comparisons and arithmetic;
Nat.min below is only the specification of those executed branches. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergePassSetup
open DeterministicSpectralRegularisation NLARealMergePassSetup

def chunkArgsProgram : Program := [
  .indexLiteral 114362 0 1,.indexLiteral 114367 3 2,
  .indexAdd 114360 114354 114351 3,.indexBranchLT 114360 114350 4 5,
  .indexAdd 114361 114360 114362 6,.indexAdd 114361 114350 114362 6,
  .indexAdd 114360 114361 114351 7,.indexBranchLT 114360 114350 8 9,
  .indexAdd 114363 114360 114362 10,.indexAdd 114363 114350 114362 10,
  .indexSub 114320 114361 114354 11,.indexSub 114321 114363 114361 12,
  .indexMul 114368 114354 114367 13,.indexMul 114369 114361 114367 14,
  .indexAdd 114322 114352 114368 15,.indexAdd 114323 114352 114369 16,
  .indexAdd 114324 114353 114368 17,.halt]

def readyState (s : MachineState) : MachineState :=
  let n:=s.indices 114350
  let w:=s.indices 114351
  let off:=s.indices 114354
  let mid:=middle n w off
  let last:=finish n w off
  let f:=Function.update s.indices 114362 0
  let f:=Function.update f 114367 3
  let f:=Function.update f 114360 (off+w)
  let f:=Function.update f 114361 mid
  let f:=Function.update f 114360 (mid+w)
  let f:=Function.update f 114363 last
  let f:=Function.update f 114320 (mid-off)
  let f:=Function.update f 114321 (last-mid)
  let f:=Function.update f 114368 (3*off)
  let f:=Function.update f 114369 (3*mid)
  let f:=Function.update f 114322 (s.indices 114352+3*off)
  let f:=Function.update f 114323 (s.indices 114352+3*mid)
  {s with pc:=17,indices:=Function.update f 114324 (s.indices 114353+3*off)}

theorem chunkArgsProgram_length : chunkArgsProgram.length=18 := by rfl

theorem chunkArgs_execute_two_full (s : MachineState) (hpc : s.pc=0)
    (hM : s.indices 114354+s.indices 114351 < s.indices 114350)
    (hF : (s.indices 114354+s.indices 114351)+s.indices 114351 < s.indices 114350) :
    execute chunkArgsProgram 15 s=some (readyState s) := by
  have hm : middle (s.indices 114350) (s.indices 114351) (s.indices 114354)=
      s.indices 114354+s.indices 114351:=min_eq_left hM.le
  have hf : finish (s.indices 114350) (s.indices 114351) (s.indices 114354)=
      (s.indices 114354+s.indices 114351)+s.indices 114351 := by
    unfold finish
    rw [hm,min_eq_left hF.le]
  simp [execute,step,chunkArgsProgram,readyState,hpc,hM,hF,hm,hf,Nat.mul_comm]

theorem chunkArgs_execute_last_right (s : MachineState) (hpc : s.pc=0)
    (hM : s.indices 114354+s.indices 114351 < s.indices 114350)
    (hF : ¬ (s.indices 114354+s.indices 114351)+s.indices 114351 < s.indices 114350) :
    execute chunkArgsProgram 15 s=some (readyState s) := by
  have hm : middle (s.indices 114350) (s.indices 114351) (s.indices 114354)=
      s.indices 114354+s.indices 114351:=min_eq_left hM.le
  have hf : finish (s.indices 114350) (s.indices 114351) (s.indices 114354)=s.indices 114350 := by
    unfold finish
    rw [hm,min_eq_right (not_lt.mp hF)]
  simp [execute,step,chunkArgsProgram,readyState,hpc,hM,hF,hm,hf,Nat.mul_comm]

theorem chunkArgs_execute_last_left (s : MachineState) (hpc : s.pc=0)
    (hM : ¬ s.indices 114354+s.indices 114351 < s.indices 114350) :
    execute chunkArgsProgram 15 s=some (readyState s) := by
  have hm : middle (s.indices 114350) (s.indices 114351) (s.indices 114354)=s.indices 114350 :=
    min_eq_right (not_lt.mp hM)
  have hF : ¬ s.indices 114350+s.indices 114351 < s.indices 114350:=by omega
  have hf : finish (s.indices 114350) (s.indices 114351) (s.indices 114354)=s.indices 114350 := by
    unfold finish
    rw [hm,min_eq_right (by omega)]
  simp [execute,step,chunkArgsProgram,readyState,hpc,hM,hF,hm,hf,Nat.mul_comm]

theorem chunkArgs_execute (s : MachineState) (hpc : s.pc=0) :
    execute chunkArgsProgram 15 s=some (readyState s) := by
  by_cases hM : s.indices 114354+s.indices 114351 < s.indices 114350
  · by_cases hF : (s.indices 114354+s.indices 114351)+s.indices 114351 < s.indices 114350
    · exact chunkArgs_execute_two_full s hpc hM hF
    · exact chunkArgs_execute_last_right s hpc hM hF
  · exact chunkArgs_execute_last_left s hpc hM

theorem chunkArgs_halted (s : MachineState) : Halted chunkArgsProgram (readyState s) := by
  simp [Halted,chunkArgsProgram,readyState]

theorem ready_values (n width source destination offset : ℕ) (s : MachineState)
    (hN : s.indices 114350=n) (hW : s.indices 114351=width)
    (hSource : s.indices 114352=source) (hDestination : s.indices 114353=destination)
    (hOffset : s.indices 114354=offset) :
    (readyState s).indices 114320=middle n width offset-offset ∧
      (readyState s).indices 114321=finish n width offset-middle n width offset ∧
      (readyState s).indices 114322=source+3*offset ∧
      (readyState s).indices 114323=source+3*middle n width offset ∧
      (readyState s).indices 114324=destination+3*offset ∧
      (readyState s).indices 114361=middle n width offset ∧
      (readyState s).indices 114363=finish n width offset := by
  simp [readyState,hN,hW,hSource,hDestination,hOffset]

theorem ready_frames (s : MachineState) :
    (readyState s).memory=s.memory ∧ (readyState s).registers=s.registers ∧
      ∀ i, i<114320 ∨ (114325 ≤ i ∧ i<114360) ∨ 114370 ≤ i →
        (readyState s).indices i=s.indices i := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  have h114320 : i≠114320:=by omega
  have h114321 : i≠114321:=by omega
  have h114322 : i≠114322:=by omega
  have h114323 : i≠114323:=by omega
  have h114324 : i≠114324:=by omega
  have h114360 : i≠114360:=by omega
  have h114361 : i≠114361:=by omega
  have h114362 : i≠114362:=by omega
  have h114363 : i≠114363:=by omega
  have h114367 : i≠114367:=by omega
  have h114368 : i≠114368:=by omega
  have h114369 : i≠114369:=by omega
  simp only [readyState,Function.update_apply,if_false,h114320,h114321,h114322,h114323,h114324,h114360,h114361,h114362,h114363,h114367,h114368,h114369]

end NLAFastL1RecordMergePassSetup
end
