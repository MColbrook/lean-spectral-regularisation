module

public import SpectralRegularisation.Implementation.NewtonStepMachineWork

@[expose] public section

/-! Actual precision-doubling outer control. The initialized scalar table
and dyadic capacity are explicit entry promises at this layer; neither is
silently claimed to have been constructed by this loop. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLANewtonReciprocalLoop

open DeterministicSpectralRegularisation NLAPolynomialDegree NLANewtonReciprocal
  NLANewtonStepMachine

def loopGuard (code : Program) : Instruction :=
  .indexBranchLT 1025 1024 2 ((newtonProgram code).length+2)

def loopPrefix (code : Program) : Program := [
  .indexLiteral 1025 1 1, loopGuard code]

def reciprocalLoopProgram (code : Program) : Program :=
  embedProgram (loopPrefix code) (newtonProgram code) [.halt] (loopGuard code)

theorem loopPrefix_length (code : Program) : (loopPrefix code).length = 2 := by rfl

theorem reciprocalLoopProgram_length (code : Program) :
    (reciprocalLoopProgram code).length = 138+2*code.length := by
  simp [reciprocalLoopProgram, embedProgram, loopPrefix_length, newtonProgram_length]
  omega

def startState (s : MachineState) : MachineState :=
  {s with pc := 1, indices := Function.update s.indices 1025 1}

theorem start_execute (code : Program) (s : MachineState) (hpc : s.pc = 0) :
    execute (reciprocalLoopProgram code) 1 s = some (startState s) := by
  simp [execute, step, reciprocalLoopProgram, embedProgram, loopPrefix, hpc, startState]

theorem initial_guard (code : Program) (s : MachineState) :
    (reciprocalLoopProgram code)[(startState s).pc]? = some (loopGuard code) := by
  simp [reciprocalLoopProgram, embedProgram, loopPrefix, startState]

theorem guard_continue (code : Program) (s : MachineState)
    (hGuard : (reciprocalLoopProgram code)[s.pc]? = some (loopGuard code))
    (hLess : s.indices 1025 < s.indices 1024) :
    execute (reciprocalLoopProgram code) 1 s = some {s with pc := 2} := by
  simp [execute, step, hGuard, loopGuard, hLess]

theorem guard_finish (code : Program) (s : MachineState)
    (hGuard : (reciprocalLoopProgram code)[s.pc]? = some (loopGuard code))
    (hNotLess : ¬ s.indices 1025 < s.indices 1024) :
    execute (reciprocalLoopProgram code) 1 s =
      some {s with pc := (newtonProgram code).length+2} := by
  simp [execute, step, hGuard, loopGuard, hNotLess]

theorem final_halted (code : Program) (s : MachineState) :
    Halted (reciprocalLoopProgram code) {s with pc := (newtonProgram code).length+2} := by
  have h := after_instruction (loopPrefix code) (newtonProgram code) [.halt] (loopGuard code) 0
  simpa [Halted, reciprocalLoopProgram, loopPrefix_length, Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using h

/-- The natural stage is a proof index, not a machine register or log opcode.
All tests and every precision-doubling step are actually executed. -/
theorem loop_from_stage (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock) (K wb : ℕ) (f : Polynomial ℂ)
    (hf : f.degree < ((2^K : ℕ) : WithBot ℕ)) :
    ∀ remaining j, j+remaining = K → ∀ initial : MachineState,
      initial.indices 1024 = 2^K → initial.indices 1025 = 2^j → initial.indices 1026 = wb →
      (reciprocalLoopProgram code)[initial.pc]? = some (loopGuard code) →
      (∀ i < 2^K, readComplex initial.memory wb i = f.coeff i) →
      (∀ i < 2^K, readComplex initial.memory (wb+2*(2^K)) i = (inverseApprox f j).coeff i) →
      ∃ steps final, execute (reciprocalLoopProgram code) steps initial = some final ∧
        Halted (reciprocalLoopProgram code) final ∧
        final.pc = (newtonProgram code).length+2 ∧
        final.indices 1024 = 2^K ∧ final.indices 1025 = 2^K ∧ final.indices 1026 = wb ∧
        (∀ i < 2^K, readComplex final.memory wb i = f.coeff i) ∧
        (∀ i < 2^K, readComplex final.memory (wb+2*(2^K)) i = (inverseApprox f K).coeff i) ∧
        (∀ addr, addr < wb+2*(2^K) ∨ wb+10*(2^K)+scratchWords (2^K) ≤ addr →
          final.memory addr = initial.memory addr) ∧
        (∀ i, 1035 ≤ i → final.indices i = initial.indices i) ∧
        (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
        steps ≤ remaining*(2*clock (2^K)+48*(2^K)+102)+1 := by
  intro remaining
  induction remaining with
  | zero =>
    intro j hj initial hP hN hW hGuard hF hG
    have hjK : j = K := by omega
    subst j
    have hFinish := guard_finish code initial hGuard (by rw [hP, hN]; omega)
    refine ⟨1, {initial with pc := (newtonProgram code).length+2}, hFinish,
      final_halted code initial, rfl, hP, hN, hW, hF, hG, ?_, ?_, ?_, by omega⟩
    · intro addr _; rfl
    · intro i _; rfl
    · intro i _; rfl
  | succ remaining ih =>
    intro j hj initial hP hN hW hGuard hF hG
    have hjK : j < K := by omega
    have hjLe : j ≤ K := by omega
    have hStepLe : j+1 ≤ K := by omega
    have hn : 0 < (2:ℕ)^j := by positivity
    have hDouble : 2*((2:ℕ)^j) ≤ 2^K := by
      have h := Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) hStepLe
      simpa only [pow_succ, Nat.mul_comm] using h
    have hPowLess : (2:ℕ)^j < 2^K := by
      have h : (2:ℕ)^j < 2*((2:ℕ)^j) := by omega
      exact h.trans_le hDouble
    have hContinue := guard_continue code initial hGuard (by simpa [hP, hN] using hPowLess)
    have hGdegree : (inverseApprox f j).degree < ((2^K : ℕ) : WithBot ℕ) :=
      (inverseApprox_degree f j).trans_le (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) hjLe)
    obtain ⟨t, middle, hBody, hStop, hPc, hSpace, hNew, hSource, hMem, hIx, hReal, hCost⟩ :=
      newtonProgram_in_caller (loopPrefix code) [.halt] (loopGuard code) code scratchWords clock backend
        (2^K) (2^j) wb hn hDouble f (inverseApprox f j) hf hGdegree
        {initial with pc := 2} (by simp [loopPrefix_length]) hP hN hW hF hG
    change execute (reciprocalLoopProgram code) t {initial with pc := 2} = some middle at hBody
    change (reciprocalLoopProgram code)[middle.pc]? = some (loopGuard code) at hStop
    have hNext : middle.indices 1025 = 2^(j+1) := by
      simpa only [pow_succ, Nat.mul_comm] using hSpace.precision
    have hNew' : ∀ i < 2^K, readComplex middle.memory (wb+2*(2^K)) i = (inverseApprox f (j+1)).coeff i := by
      simpa only [inverseApprox] using hNew
    obtain ⟨tr, final, hRest, hHalt, hPcf, hPf, hNf, hWf, hFf, hGf, hMf, hIf, hRf, hCr⟩ :=
      ih (j+1) (by omega) middle hSpace.capacity hNext hSpace.origin hStop hSource hNew'
    have hFirst := NLAScalarTrialSelector.execute_trans _ 1 t initial _ middle hContinue hBody
    have hAll := NLAScalarTrialSelector.execute_trans _ (1+t) tr initial middle final hFirst hRest
    refine ⟨1+t+tr, final, hAll, hHalt, hPcf, hPf, hNf, hWf, hFf, hGf, ?_, ?_, ?_, ?_⟩
    · intro addr hAddr; exact (hMf addr hAddr).trans (hMem addr hAddr)
    · intro i hi; exact (hIf i hi).trans (hIx i hi)
    · intro i hi; exact (hRf i hi).trans (hReal i hi)
    · calc
        1+t+tr ≤ (2*clock (2^K)+48*(2^K)+102)+
            (remaining*(2*clock (2^K)+48*(2^K)+102)+1) := by omega
        _ = (remaining+1)*(2*clock (2^K)+48*(2^K)+102)+1 := by ring

/-- Starting with the ordinary initialized scalar table, the code compares
the live precision and capacity and executes exactly the required stages.
No stage count or logarithm is supplied to the machine. -/
theorem reciprocalLoopProgram_correct (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock) (K wb : ℕ) (f : Polynomial ℂ)
    (hf : f.degree < ((2^K : ℕ) : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0)
    (hP : initial.indices 1024 = 2^K) (hW : initial.indices 1026 = wb)
    (hF : ∀ i < 2^K, readComplex initial.memory wb i = f.coeff i)
    (hG : ∀ i < 2^K, readComplex initial.memory (wb+2*(2^K)) i = (inverseApprox f 0).coeff i) :
    ∃ steps final, execute (reciprocalLoopProgram code) steps initial = some final ∧
      Halted (reciprocalLoopProgram code) final ∧ final.pc = 137+2*code.length ∧
      final.indices 1024 = 2^K ∧ final.indices 1025 = 2^K ∧ final.indices 1026 = wb ∧
      (∀ i < 2^K, readComplex final.memory wb i = f.coeff i) ∧
      (∀ i < 2^K, readComplex final.memory (wb+2*(2^K)) i = (inverseApprox f K).coeff i) ∧
      (∀ addr, addr < wb+2*(2^K) ∨ wb+10*(2^K)+scratchWords (2^K) ≤ addr →
        final.memory addr = initial.memory addr) ∧
      (∀ i, 1035 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ K*(2*clock (2^K)+48*(2^K)+102)+2 := by
  obtain ⟨t, final, hRun, hHalt, hPc, hPf, hNf, hWf, hFf, hGf, hMf, hIf, hRf, hCost⟩ :=
    loop_from_stage code scratchWords clock backend K wb f hf K 0 (by omega) (startState initial)
      (by simpa [startState] using hP) (by simp [startState])
      (by simpa [startState] using hW) (initial_guard code initial) hF hG
  have hAll := NLAScalarTrialSelector.execute_trans _ 1 t initial (startState initial) final
    (start_execute code initial hpc) hRun
  refine ⟨1+t, final, hAll, hHalt, by rw [newtonProgram_length] at hPc; omega,
    hPf, hNf, hWf, hFf, hGf, hMf, ?_, hRf, by omega⟩
  intro i hi
  simpa [startState, Function.update_of_ne (by omega : i ≠ 1025)] using hIf i hi

theorem reciprocalLoopProgram_in_caller (before after : Program) (stop : Instruction)
    (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock) (K wb : ℕ) (f : Polynomial ℂ)
    (hf : f.degree < ((2^K : ℕ) : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hP : initial.indices 1024 = 2^K) (hW : initial.indices 1026 = wb)
    (hF : ∀ i < 2^K, readComplex initial.memory wb i = f.coeff i)
    (hG : ∀ i < 2^K, readComplex initial.memory (wb+2*(2^K)) i = (inverseApprox f 0).coeff i) :
    ∃ steps final, execute (embedProgram before (reciprocalLoopProgram code) after stop) steps initial = some final ∧
      (embedProgram before (reciprocalLoopProgram code) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+(137+2*code.length) ∧
      final.indices 1024 = 2^K ∧ final.indices 1025 = 2^K ∧ final.indices 1026 = wb ∧
      (∀ i < 2^K, readComplex final.memory wb i = f.coeff i) ∧
      (∀ i < 2^K, readComplex final.memory (wb+2*(2^K)) i = (inverseApprox f K).coeff i) ∧
      (∀ addr, addr < wb+2*(2^K) ∨ wb+10*(2^K)+scratchWords (2^K) ≤ addr →
        final.memory addr = initial.memory addr) ∧
      (∀ i, 1035 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ K*(2*clock (2^K)+48*(2^K)+102)+2 := by
  obtain ⟨t, final, hRun, hHalt, hPc, hPf, hNf, hWf, hFf, hGf, hMf, hIf, hRf, hCost⟩ :=
    reciprocalLoopProgram_correct code scratchWords clock backend K wb f hf
      {initial with pc := 0} rfl hP hW hF hG
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before (reciprocalLoopProgram code) after stop t
    {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨t, relocateState before.length final, hAll,
    embedProgram_halt_target before (reciprocalLoopProgram code) after stop final hHalt,
    congrArg (before.length+·) hPc, hPf, hNf, hWf, hFf, hGf, hMf, hIf, hRf, hCost⟩

end NLANewtonReciprocalLoop

end
