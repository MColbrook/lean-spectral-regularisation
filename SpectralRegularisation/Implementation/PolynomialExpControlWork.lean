module

public import SpectralRegularisation.Implementation.PolynomialExpSetupWork

@[expose] public section

noncomputable section
namespace NLAPolynomialExpControl
open DeterministicSpectralRegularisation NLAPolynomialExpProgram

def maximumResult (s : MachineState) : MachineState :=
  {s with pc := 2, indices := Function.update s.indices 105 (max (s.indices 5000) (s.indices 5001))}

theorem maximum_execution (s : MachineState) (hpc : s.pc=0) (hz : s.indices 7=0) :
    execute maximumProgram 2 s=some (maximumResult s) ∧ Halted maximumProgram (maximumResult s) := by
  constructor
  · by_cases h : s.indices 5000 < s.indices 5001
    · simp [execute,step,maximumProgram,hpc,h,hz,maximumResult,max_eq_right (Nat.le_of_lt h)]
    · simp [execute,step,maximumProgram,hpc,h,hz,maximumResult,max_eq_left (Nat.le_of_not_gt h)]
  · rfl

theorem maximum_call (k : ℕ) (s : MachineState) (hpc : s.pc=address k 1) (hz : s.indices 7=0) :
    execute (rootProgram k) 3 s=some (callResult k 1 2 (maximumResult {s with pc := 0})) := by
  obtain ⟨he,hh⟩ := maximum_execution {s with pc := 0} rfl hz
  exact execute_call k 1 2 maximumProgram (by decide) rfl s _ hpc 2 he hh

def negativeResult (s : MachineState) : MachineState :=
  {s with pc := 2, registers := Function.update (Function.update s.registers 8 (-1)) 9 0}

theorem negative_execution (s : MachineState) (hpc : s.pc=0) :
    execute negativeProgram 2 s=some (negativeResult s) ∧ Halted negativeProgram (negativeResult s) := by
  exact ⟨by simp [execute,step,negativeProgram,hpc,negativeResult],rfl⟩

theorem negative_call (k : ℕ) (s : MachineState) (hpc : s.pc=address k 13) :
    execute (rootProgram k) 3 s=some (callResult k 13 14 (negativeResult {s with pc := 0})) ∧
      (callResult k 13 14 (negativeResult {s with pc := 0})).registers 8 = -1 ∧
      (callResult k 13 14 (negativeResult {s with pc := 0})).registers 9 = 0 := by
  obtain ⟨he,hh⟩ := negative_execution {s with pc := 0} rfl
  exact ⟨execute_call k 13 14 negativeProgram (by decide) rfl s _ hpc 2 he hh,rfl,rfl⟩

theorem capacity_call (k Q : ℕ) (s : MachineState) (hpc : s.pc=address k 2) (hQ : s.indices 105=Q) :
    ∃ final, execute (rootProgram k) (3*Nat.clog 2 Q+6) s=some final ∧
      final.pc=address k 3 ∧ final.indices 100=Nat.clog 2 Q ∧ final.indices 103=2^(Nat.clog 2 Q) ∧
      Q≤2^(Nat.clog 2 Q) ∧ 0<2^(Nat.clog 2 Q) ∧ 2^(Nat.clog 2 Q)<2*max 1 Q ∧
      final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ r, r≠100 → r≠102 → r≠103 → r≠104 → final.indices r=s.indices r) := by
  obtain ⟨result,he,hh,hp,hK,hP,hLow,hPositive,hHigh,hMinimal,hQResult,hm,hr,hi⟩ :=
    NLANaturalCeilLog.ceilLogProgram_correct Q {s with pc := 0} rfl hQ
  exact ⟨callResult k 2 3 result,
    execute_call k 2 3 NLANaturalCeilLog.ceilLogProgram (by decide) rfl s result hpc _ he hh,
    rfl,hK,(by change result.indices 103=2^(Nat.clog 2 Q);simpa only [hK] using hP),by simpa only [hP,hK] using hLow,
    by simpa only [hP,hK] using hPositive,by simpa only [hP,hK] using hHigh,hm,hr,hi⟩

end NLAPolynomialExpControl
