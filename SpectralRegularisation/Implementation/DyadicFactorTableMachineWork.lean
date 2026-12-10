module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.DyadicRootBracketWork

@[expose] public section

noncomputable section

namespace NLADyadicFactorTableMachine

open DeterministicSpectralRegularisation NLADyadicRootBracket

/-- Input120 is the number of factors and125 is the ordinary memory base.
    The table is constructed by actual field squaring, with no prepared input. -/
def factorTableProgram : Program := [
  .indexLiteral 121 0 1,
  .indexLiteral 122 1 2,
  .literal 200 (1/2) 3,
  .indexBranchLT 121 120 4 8,
  .indexAdd 124 125 121 5,
  .write 124 200 6,
  .mul 200 200 200 7,
  .indexAdd 121 121 122 3,
  .halt]

theorem factorTableProgram_length : factorTableProgram.length = 9 := by decide

def readyState (s : MachineState) : MachineState :=
  {s with
    pc := 3
    indices := Function.update (Function.update s.indices 121 0) 122 1
    registers := Function.update s.registers 200 (1/2)}

theorem readyState_execute (s : MachineState) (hpc : s.pc = 0) :
    execute factorTableProgram 3 s = some (readyState s) := by
  simp [execute,step,factorTableProgram,hpc,readyState]

def roundState (s : MachineState) : MachineState :=
  {s with
    pc := 3
    memory := Function.update s.memory (s.indices 125+s.indices 121) (s.registers 200)
    registers := Function.update s.registers 200 (s.registers 200*s.registers 200)
    indices := Function.update
      (Function.update s.indices 124 (s.indices 125+s.indices 121)) 121 (s.indices 121+1)}

theorem roundState_execute (s : MachineState) (hpc : s.pc = 4) (hOne : s.indices 122 = 1) :
    execute factorTableProgram 4 s = some (roundState s) := by
  simp [execute,step,factorTableProgram,hpc,hOne,roundState]

theorem factorTable_loop (N base remaining j : ℕ) (s : MachineState)
    (hCount : j+remaining = N) (hpc : s.pc = 3)
    (hN : s.indices 120 = N) (hJ : s.indices 121 = j)
    (hOne : s.indices 122 = 1) (hBase : s.indices 125 = base)
    (hFactor : s.registers 200 = dyadicFactor j) :
    ∃ final, execute factorTableProgram (5*remaining+1) s = some final ∧ final.pc = 8 ∧
      final.indices 121 = N ∧ final.registers 200 = dyadicFactor N ∧
      (∀ k, j ≤ k → k < N → final.memory (base+k) = dyadicFactor k) ∧
      (∀ a, a < base+j ∨ base+N ≤ a → final.memory a = s.memory a) ∧
      (∀ i, i ≠ 121 → i ≠ 124 → final.indices i = s.indices i) ∧
      (∀ i, i ≠ 200 → final.registers i = s.registers i) := by
  induction remaining generalizing j s with
  | zero =>
    have hj : j = N := by omega
    refine ⟨{s with pc := 8},?_,rfl,hJ.trans hj,?_,?_,?_,?_,?_⟩
    · simp [execute,step,factorTableProgram,hpc,hJ,hN,hj]
    · simpa [hj] using hFactor
    · intro k hk hkN; omega
    · intro a ha; rfl
    · intro i hi hi'; rfl
    · intro i hi; rfl
  | succ remaining ih =>
    have hjN : j < N := by omega
    have hGuard : execute factorTableProgram 1 s = some {s with pc := 4} := by
      simp [execute,step,factorTableProgram,hpc,hJ,hN,hjN]
    have hRound := roundState_execute {s with pc := 4} rfl hOne
    have hFactor' : (roundState {s with pc := 4}).registers 200 = dyadicFactor (j+1) := by
      simp [roundState,hFactor,dyadicFactor_succ,pow_two]
    obtain ⟨final,hRest,hPc,hJf,hFf,hTable,hMem,hIx,hReg⟩ :=
      ih (j+1) (roundState {s with pc := 4}) (by omega) rfl
        (by simpa [roundState] using hN) (by simp [roundState,hJ])
        (by simpa [roundState] using hOne) (by simpa [roundState] using hBase) hFactor'
    refine ⟨final,?_,hPc,hJf,hFf,?_,?_,?_,?_⟩
    · have hTrace := NLAScalarTrialSelector.execute_trans factorTableProgram 1 4 s
        {s with pc := 4} (roundState {s with pc := 4}) hGuard hRound
      have hAll := NLAScalarTrialSelector.execute_trans factorTableProgram (1+4) (5*remaining+1) s
        (roundState {s with pc := 4}) final hTrace hRest
      simpa only [show 5*(remaining+1)+1 = (1+4)+(5*remaining+1) by omega] using hAll
    · intro k hjk hkN
      by_cases hEq : k = j
      · subst k
        rw [hMem (base+j) (Or.inl (by omega))]
        simp [roundState,hBase,hJ,hFactor]
      · exact hTable k (by omega) hkN
    · intro a ha
      have hRange : a < base+(j+1) ∨ base+N ≤ a := by omega
      rw [hMem a hRange]
      simp only [roundState]
      have hNe : a ≠ s.indices 125+s.indices 121 := by rw [hBase,hJ]; omega
      exact Function.update_of_ne hNe _ _
    · intro i hi121 hi124
      rw [hIx i hi121 hi124]
      simp [roundState,Function.update_of_ne hi121,Function.update_of_ne hi124]
    · intro i hi200
      rw [hReg i hi200]
      simp [roundState,Function.update_of_ne hi200]

/-- All setup, reads, writes, tests and arithmetic are charged, including N=0.
    Only the output table and the declared scratch fields can change. -/
theorem factorTableProgram_correct (N base : ℕ) (initial : MachineState)
    (hpc : initial.pc = 0) (hN : initial.indices 120 = N) (hBase : initial.indices 125 = base) :
    ∃ final, execute factorTableProgram (5*N+4) initial = some final ∧
      Halted factorTableProgram final ∧ final.pc = 8 ∧
      final.indices 121 = N ∧ final.registers 200 = dyadicFactor N ∧
      (∀ k, k < N → final.memory (base+k) = dyadicFactor k) ∧
      (∀ a, a < base ∨ base+N ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, i ≠ 121 → i ≠ 122 → i ≠ 124 → final.indices i = initial.indices i) ∧
      (∀ i, i ≠ 200 → final.registers i = initial.registers i) := by
  have hSetup := readyState_execute initial hpc
  obtain ⟨final,hLoop,hPc,hJ,hF,hTable,hMem,hIx,hReg⟩ :=
    factorTable_loop N base N 0 (readyState initial) (by omega) rfl
      (by simpa [readyState] using hN) (by simp [readyState]) (by simp [readyState])
      (by simpa [readyState] using hBase) (by simp [readyState,dyadicFactor])
  have hAll := NLAScalarTrialSelector.execute_trans factorTableProgram 3 (5*N+1)
    initial (readyState initial) final hSetup hLoop
  refine ⟨final,?_,?_,hPc,hJ,hF,?_,?_,?_,?_⟩
  · simpa only [show 5*N+4 = 3+(5*N+1) by omega] using hAll
  · simp [Halted,hPc,factorTableProgram]
  · intro k hk; exact hTable k (by omega) hk
  · intro a ha; exact hMem a (by simpa using ha)
  · intro i hi121 hi122 hi124
    rw [hIx i hi121 hi124]
    simp [readyState,Function.update_of_ne hi121,Function.update_of_ne hi122]
  · intro i hi200
    rw [hReg i hi200]
    simp [readyState,Function.update_of_ne hi200]

theorem factorTableProgram_in_caller (before after : Program) (stop : Instruction)
    (N base : ℕ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hN : initial.indices 120 = N) (hBase : initial.indices 125 = base) :
    ∃ final, execute (embedProgram before factorTableProgram after stop) (5*N+4) initial = some final ∧
      (embedProgram before factorTableProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+8 ∧ final.indices 121 = N ∧
      final.registers 200 = dyadicFactor N ∧
      (∀ k, k < N → final.memory (base+k) = dyadicFactor k) ∧
      (∀ a, a < base ∨ base+N ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, i ≠ 121 → i ≠ 122 → i ≠ 124 → final.indices i = initial.indices i) ∧
      (∀ i, i ≠ 200 → final.registers i = initial.registers i) := by
  obtain ⟨final,hRun,hHalt,hPc,hJ,hF,hTable,hMem,hIx,hReg⟩ :=
    factorTableProgram_correct N base {initial with pc := 0} rfl hN hBase
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before factorTableProgram after stop (5*N+4)
    {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length final,hAll,
    embedProgram_halt_target before factorTableProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hJ,hF,hTable,hMem,hIx,hReg⟩

end NLADyadicFactorTableMachine

end
