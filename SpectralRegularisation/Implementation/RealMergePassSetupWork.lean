module

public import SpectralRegularisation

@[expose] public section

/-! Charged argument preparation for one pair of merge-sort runs. Width,
length, original bases and offset are ordinary cached index words5000..4.
Both clipped ends are computed with index comparisons and arithmetic;
Nat.min below is only the specification of those executed branches. -/
noncomputable section
set_option autoImplicit false
namespace NLARealMergePassSetup
open DeterministicSpectralRegularisation

def middle (n width offset : ℕ) : ℕ:=min (offset+width) n
def finish (n width offset : ℕ) : ℕ:=min (middle n width offset+width) n

def chunkArgsProgram : Program := [
  .indexLiteral 5012 0 1,.indexAdd 5010 5004 5001 2,
  .indexBranchLT 5010 5000 3 4,
  .indexAdd 5011 5010 5012 5,.indexAdd 5011 5000 5012 5,
  .indexAdd 5010 5011 5001 6,.indexBranchLT 5010 5000 7 8,
  .indexAdd 5013 5010 5012 9,.indexAdd 5013 5000 5012 9,
  .indexSub 0 5011 5004 10,.indexSub 1 5013 5011 11,
  .indexAdd 15 5002 5004 12,.indexAdd 16 5002 5011 13,
  .indexAdd 17 5003 5004 14,.halt]

def readyState (s : MachineState) : MachineState :=
  let n:=s.indices 5000
  let w:=s.indices 5001
  let off:=s.indices 5004
  let mid:=middle n w off
  let last:=finish n w off
  let f:=Function.update s.indices 5012 0
  let f:=Function.update f 5010 (off+w)
  let f:=Function.update f 5011 mid
  let f:=Function.update f 5010 (mid+w)
  let f:=Function.update f 5013 last
  let f:=Function.update f 0 (mid-off)
  let f:=Function.update f 1 (last-mid)
  let f:=Function.update f 15 (s.indices 5002+off)
  let f:=Function.update f 16 (s.indices 5002+mid)
  {s with pc:=14,indices:=Function.update f 17 (s.indices 5003+off)}

theorem chunkArgsProgram_length : chunkArgsProgram.length=15 := by rfl

theorem chunkArgs_execute_two_full (s : MachineState) (hpc : s.pc=0)
    (hM : s.indices 5004+s.indices 5001 < s.indices 5000)
    (hF : (s.indices 5004+s.indices 5001)+s.indices 5001 < s.indices 5000) :
    execute chunkArgsProgram 12 s=some (readyState s) := by
  have hm : middle (s.indices 5000) (s.indices 5001) (s.indices 5004)=
      s.indices 5004+s.indices 5001:=min_eq_left hM.le
  have hf : finish (s.indices 5000) (s.indices 5001) (s.indices 5004)=
      (s.indices 5004+s.indices 5001)+s.indices 5001 := by
    unfold finish
    rw [hm,min_eq_left hF.le]
  simp [execute,step,chunkArgsProgram,readyState,hpc,hM,hF,hm,hf]

theorem chunkArgs_execute_last_right (s : MachineState) (hpc : s.pc=0)
    (hM : s.indices 5004+s.indices 5001 < s.indices 5000)
    (hF : ¬ (s.indices 5004+s.indices 5001)+s.indices 5001 < s.indices 5000) :
    execute chunkArgsProgram 12 s=some (readyState s) := by
  have hm : middle (s.indices 5000) (s.indices 5001) (s.indices 5004)=
      s.indices 5004+s.indices 5001:=min_eq_left hM.le
  have hf : finish (s.indices 5000) (s.indices 5001) (s.indices 5004)=s.indices 5000 := by
    unfold finish
    rw [hm,min_eq_right (not_lt.mp hF)]
  simp [execute,step,chunkArgsProgram,readyState,hpc,hM,hF,hm,hf]

theorem chunkArgs_execute_last_left (s : MachineState) (hpc : s.pc=0)
    (hM : ¬ s.indices 5004+s.indices 5001 < s.indices 5000) :
    execute chunkArgsProgram 12 s=some (readyState s) := by
  have hm : middle (s.indices 5000) (s.indices 5001) (s.indices 5004)=s.indices 5000 :=
    min_eq_right (not_lt.mp hM)
  have hF : ¬ s.indices 5000+s.indices 5001 < s.indices 5000:=by omega
  have hf : finish (s.indices 5000) (s.indices 5001) (s.indices 5004)=s.indices 5000 := by
    unfold finish
    rw [hm,min_eq_right (by omega)]
  simp [execute,step,chunkArgsProgram,readyState,hpc,hM,hF,hm,hf]

theorem chunkArgs_execute (s : MachineState) (hpc : s.pc=0) :
    execute chunkArgsProgram 12 s=some (readyState s) := by
  by_cases hM : s.indices 5004+s.indices 5001 < s.indices 5000
  · by_cases hF : (s.indices 5004+s.indices 5001)+s.indices 5001 < s.indices 5000
    · exact chunkArgs_execute_two_full s hpc hM hF
    · exact chunkArgs_execute_last_right s hpc hM hF
  · exact chunkArgs_execute_last_left s hpc hM

theorem chunkArgs_halted (s : MachineState) : Halted chunkArgsProgram (readyState s) := by
  simp [Halted,chunkArgsProgram,readyState]

theorem ready_values (n width source destination offset : ℕ) (s : MachineState)
    (hN : s.indices 5000=n) (hW : s.indices 5001=width)
    (hSource : s.indices 5002=source) (hDestination : s.indices 5003=destination)
    (hOffset : s.indices 5004=offset) :
    (readyState s).indices 0=middle n width offset-offset ∧
      (readyState s).indices 1=finish n width offset-middle n width offset ∧
      (readyState s).indices 15=source+offset ∧
      (readyState s).indices 16=source+middle n width offset ∧
      (readyState s).indices 17=destination+offset ∧
      (readyState s).indices 5011=middle n width offset ∧
      (readyState s).indices 5013=finish n width offset := by
  simp [readyState,hN,hW,hSource,hDestination,hOffset]

theorem ready_frames (s : MachineState) :
    (readyState s).memory=s.memory ∧ (readyState s).registers=s.registers ∧
      ∀ i, (20 ≤ i ∧ i < 5010) ∨ 5014 ≤ i → (readyState s).indices i=s.indices i := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  have h0 : i≠0:=by omega
  have h1 : i≠1:=by omega
  have h15 : i≠15:=by omega
  have h16 : i≠16:=by omega
  have h17 : i≠17:=by omega
  have h10 : i≠5010:=by omega
  have h11 : i≠5011:=by omega
  have h12 : i≠5012:=by omega
  have h13 : i≠5013:=by omega
  simp [readyState,Function.update_of_ne,h0,h1,h15,h16,h17,h10,h11,h12,h13]

end NLARealMergePassSetup
end
