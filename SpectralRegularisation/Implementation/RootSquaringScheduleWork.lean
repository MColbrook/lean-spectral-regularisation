module

/- Compute the paper's least dyadic power by charged natural instructions.
   Reuses ROOT's independently reviewed NaturalCeilLogWork, itself using
   pinned Mathlib Nat.clog facts and ordinary field-RAM index operations. -/
public import SpectralRegularisation.Implementation.NaturalCeilLogWork

@[expose] public section

noncomputable section
namespace NLARootSquaringSchedule
open DeterministicSpectralRegularisation NLANaturalCeilLog

def threshold (m : ℕ) : ℕ := 2^38*m^3
def exponent (m : ℕ) : ℕ := Nat.clog 2 (threshold m)
def rootPower (m : ℕ) : ℕ := 2^(exponent m)

theorem threshold_positive (m : ℕ) (hm : 0 < m) : 0 < threshold m := by
  unfold threshold;positivity

theorem threshold_le_rootPower (m : ℕ) : threshold m ≤ rootPower m :=
  Nat.le_pow_clog (by decide : 1 < (2:ℕ)) _

theorem rootPower_positive (m : ℕ) : 0 < rootPower m := by unfold rootPower;positivity

theorem exponent_log_bound (m : ℕ) : exponent m ≤ 38+3*Nat.clog 2 m := by
  apply clog_le_of_le_power
  have hm : m ≤ 2^(Nat.clog 2 m) := Nat.le_pow_clog (by decide : 1 < (2:ℕ)) m
  calc
    threshold m ≤ 2^38*(2^(Nat.clog 2 m))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 3)
    _ = 2^(38+3*Nat.clog 2 m) := by
      simp only [pow_add,Nat.mul_comm 3 (Nat.clog 2 m),pow_mul]

def prefixCode : Program := [
  .indexLiteral 3400 1 1,.indexSub 3401 0 3400 2,
  .indexMul 3402 3401 3401 3,.indexMul 3402 3402 3401 4,
  .indexLiteral 3403 (2^38) 5,.indexMul 105 3403 3402 6]

def tailCode : Program := [.indexAdd 3300 100 3404 15,.indexAdd 3405 103 3404 16,.halt]

def scheduleProgram : Program := embedProgram prefixCode ceilLogProgram tailCode (.indexLiteral 3404 0 14)

def prefixState (s : MachineState) : MachineState :=
  let m := s.indices 0-1
  let ix := Function.update s.indices 3400 1
  let ix := Function.update ix 3401 m
  let ix := Function.update ix 3402 (m*m*m)
  let ix := Function.update ix 3403 (2^38)
  {s with pc := 6,indices := Function.update ix 105 (2^38*(m*m*m))}

def finalState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 3404 0
  let ix := Function.update ix 3300 (s.indices 100)
  {s with pc := 16,indices := Function.update ix 3405 (s.indices 103)}

theorem scheduleProgram_length : scheduleProgram.length = 17 := rfl

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute scheduleProgram 6 s = some (prefixState s) := by
  simp [execute,step,scheduleProgram,embedProgram,prefixCode,prefixState,hpc]

theorem final_execute (s : MachineState)
    (hFetch : scheduleProgram[s.pc]? = some (.indexLiteral 3404 0 14)) :
    execute scheduleProgram 3 s = some (finalState s) := by
  have h14 : scheduleProgram[14]? = some (.indexAdd 3300 100 3404 15) := rfl
  have h15 : scheduleProgram[15]? = some (.indexAdd 3405 103 3404 16) := rfl
  simp [execute,step,hFetch,h14,h15,finalState]

theorem scheduleProgram_correct (m : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (hCount : s.indices 0 = m+1) :
    ∃ final, execute scheduleProgram (3*exponent m+14) s = some final ∧ Halted scheduleProgram final ∧
      final.pc = 16 ∧ final.indices 3300 = exponent m ∧ final.indices 3405 = rootPower m ∧
      threshold m ≤ final.indices 3405 ∧ 0 < final.indices 3405 ∧
      final.indices 3405 < 2*max 1 (threshold m) ∧
      (∀ j : ℕ, threshold m ≤ 2^j → final.indices 3300 ≤ j ∧ final.indices 3405 ≤ 2^j) ∧
      final.indices 0 = m+1 ∧ final.indices 15 = s.indices 15 ∧ final.indices 17 = s.indices 17 ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ r, 3406 ≤ r → final.indices r = s.indices r) := by
  have hQ : (prefixState s).indices 105 = threshold m := by
    simp [prefixState,hCount,threshold,pow_succ,pow_two]
  obtain ⟨a,hRun,hStop,hPc,hK,hPower,hLower,hPos,hUpper,hLeast,hInput,hMemory,hReal,hIndices⟩ :=
    ceilLogProgram_in_caller prefixCode tailCode (.indexLiteral 3404 0 14) (threshold m) (prefixState s)
      rfl hQ
  change execute scheduleProgram (3*Nat.clog 2 (threshold m)+5) (prefixState s) = some a at hRun
  have hFinish := final_execute a hStop
  have hTrace : execute scheduleProgram (6+(3*Nat.clog 2 (threshold m)+5)+3) s = some (finalState a) := by
    rw [execute_add,execute_add,setup_execute s hpc,Option.bind_some,hRun,Option.bind_some,hFinish]
  refine ⟨finalState a,?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,hMemory,hReal,?_⟩
  · simpa only [exponent,show 3*Nat.clog 2 (threshold m)+14 = 6+(3*Nat.clog 2 (threshold m)+5)+3 by omega] using hTrace
  · change scheduleProgram[16]? = some .halt;rfl
  · simpa [finalState,exponent] using hK
  · simpa [finalState,rootPower,exponent,hK] using hPower
  · simpa [finalState] using hLower
  · simpa [finalState] using hPos
  · simpa [finalState] using hUpper
  · intro j hj;simpa [finalState] using hLeast j hj
  · simpa [finalState,prefixState,hCount] using hIndices 0 (by decide) (by decide) (by decide) (by decide)
  · simpa [finalState,prefixState] using hIndices 15 (by decide) (by decide) (by decide) (by decide)
  · simpa [finalState,prefixState] using hIndices 17 (by decide) (by decide) (by decide) (by decide)
  · intro r hr
    rw [show (finalState a).indices r = a.indices r by
      simp [finalState,Function.update_of_ne (by omega : r ≠ 3300),
        Function.update_of_ne (by omega : r ≠ 3404),Function.update_of_ne (by omega : r ≠ 3405)]]
    rw [hIndices r (by omega) (by omega) (by omega) (by omega)]
    simp [prefixState,Function.update_of_ne (by omega : r ≠ 105),Function.update_of_ne (by omega : r ≠ 3400),
      Function.update_of_ne (by omega : r ≠ 3401),Function.update_of_ne (by omega : r ≠ 3402),
      Function.update_of_ne (by omega : r ≠ 3403)]

end NLARootSquaringSchedule
end
