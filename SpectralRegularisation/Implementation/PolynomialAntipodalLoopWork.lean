module

public import SpectralRegularisation.Implementation.PolynomialAntipodalMachineWork

@[expose] public section

noncomputable section
namespace NLAPolynomialAntipodalLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAPolynomialAntipodalMachine

structure AntipodalInvariant (initial : MachineState) (source output : ℕ)
    (c : ℕ → ℂ) (j : ℕ) (s : MachineState) : Prop where
  sourceCursor : s.indices 4 = source+2*j
  destinationCursor : s.indices 5 = output+2*j
  coefficients : ∀ i < j, readComplex s.memory output i = c i*((-1 : ℂ)^i)
  memory : ∀ x, x < output ∨ output+2*j ≤ x → s.memory x = initial.memory x
  indices : ∀ r, 6 ≤ r → s.indices r = initial.indices r
  registers : ∀ r, 4 ≤ r → s.registers r = initial.registers r
  sign : s.registers 0 = (-1 : ℝ)^j
  negativeOne : s.registers 1 = -1

theorem inputCoefficient_value (initial s : MachineState) (N source output j : ℕ) (c : ℕ → ℂ)
    (hInv : AntipodalInvariant initial source output c j s) (hj : j < N)
    (hSeparate : source+2*N ≤ output ∨ output+2*N ≤ source)
    (hWords : ∀ i < N, readComplex initial.memory source i = c i) : inputCoefficient s = c j := by
  have hInput : inputCoefficient s = readComplex s.memory source j := by
    simp only [inputCoefficient,hInv.sourceCursor,readComplex]
  rw [hInput]
  have hWord : readComplex s.memory source j = readComplex initial.memory source j := by
    apply Complex.ext
    · apply hInv.memory; rcases hSeparate with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · apply hInv.memory; rcases hSeparate with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  exact hWord.trans (hWords j hj)

theorem body_invariant (initial s : MachineState) (N source output j : ℕ) (c : ℕ → ℂ)
    (hInv : AntipodalInvariant initial source output c j s) (hj : j < N)
    (hCounter : s.indices 1 = j)
    (hSeparate : source+2*N ≤ output ∨ output+2*N ≤ source)
    (hWords : ∀ i < N, readComplex initial.memory source i = c i) :
    AntipodalInvariant initial source output c (j+1) (countedLoopBump (bodyResult s) 1 2 7) := by
  have hPoint := inputCoefficient_value initial s N source output j c hInv hj hSeparate hWords
  have hNew : readComplex (bodyResult s).memory output j = c j*((-1 : ℂ)^j) := by
    have h := body_value s
    rw [hInv.destinationCursor,hPoint,hInv.sign] at h
    simpa [readComplex] using h
  have hFrame := body_memory s
  rw [hInv.destinationCursor] at hFrame
  refine {
    sourceCursor := ?_
    destinationCursor := ?_
    coefficients := ?_
    memory := ?_
    indices := ?_
    registers := ?_
    sign := ?_
    negativeOne := ?_ }
  · simp only [countedLoopBump,bodyResult,signed,stored,fields,loaded,Function.update_apply]
    norm_num
    rw [hInv.sourceCursor]
    ring
  · simp only [countedLoopBump,bodyResult,signed,stored,fields,loaded,Function.update_apply]
    norm_num
    rw [hInv.destinationCursor]
    ring
  · intro i hi
    change readComplex (bodyResult s).memory output i = _
    by_cases hOld : i < j
    · have hOldWord : readComplex (bodyResult s).memory output i = readComplex s.memory output i := by
        apply Complex.ext
        · exact hFrame _ (Or.inl (by omega))
        · exact hFrame _ (Or.inl (by omega))
      exact hOldWord.trans (hInv.coefficients i hOld)
    · have hij : i = j := by omega
      subst i; exact hNew
  · intro x hx
    change (bodyResult s).memory x = initial.memory x
    exact (hFrame x (by omega)).trans (hInv.memory x (by omega))
  · intro r hr
    have hBump : (countedLoopBump (bodyResult s) 1 2 7).indices r = (bodyResult s).indices r := by
      simp [countedLoopBump,Function.update_of_ne (by omega : r ≠ 1)]
    exact hBump.trans ((body_indices s r (by omega) (by omega)).trans (hInv.indices r hr))
  · intro r hr; exact (body_registers s r hr).trans (hInv.registers r hr)
  · change (bodyResult s).registers 0 = _
    rw [(body_sign s).1,hInv.sign,hInv.negativeOne,pow_succ]
  · change (bodyResult s).registers 1 = _
    exact (body_sign s).2.trans hInv.negativeOne

theorem ready_invariant (s : MachineState) (source output : ℕ) (c : ℕ → ℂ)
    (hSource : s.indices 15 = source) (hOutput : s.indices 16 = output) :
    AntipodalInvariant s source output c 0 (ready s) := by
  refine {
    sourceCursor := by simp [ready,hSource]
    destinationCursor := by simp [ready,hOutput]
    coefficients := by intro i hi; omega
    memory := by intro x hx; rfl
    indices := ?_
    registers := ?_
    sign := by simp [ready]
    negativeOne := by simp [ready] }
  · intro r hr
    simp [ready,Function.update_of_ne (by omega : r ≠ 1),Function.update_of_ne (by omega : r ≠ 2),
      Function.update_of_ne (by omega : r ≠ 3),Function.update_of_ne (by omega : r ≠ 4),
      Function.update_of_ne (by omega : r ≠ 5)]
  · intro r hr
    simp [ready,Function.update_of_ne (by omega : r ≠ 0),Function.update_of_ne (by omega : r ≠ 1)]

theorem body_execution (initial s : MachineState) (N source output j : ℕ) (c : ℕ → ℂ)
    (hInv : AntipodalInvariant initial source output c j s) (hj : j < N)
    (hCounter : s.indices 1 = j) (hLimit : s.indices 0 = N) (hOne : s.indices 2 = 1)
    (hSeparate : source+2*N ≤ output ∨ output+2*N ≤ source)
    (hWords : ∀ i < N, readComplex initial.memory source i = c i) :
    ∃ steps final, execute antipodalProgram steps {s with pc := 8} = some final ∧ steps ≤ 11 ∧
      antipodalProgram[final.pc]? = some (.indexAdd 1 1 2 7) ∧
      final.indices 1 = j ∧ final.indices 0 = N ∧ final.indices 2 = 1 ∧
      AntipodalInvariant initial source output c (j+1) (countedLoopBump final 1 2 7) := by
  refine ⟨11,bodyResult s,body_execute {s with pc := 8} rfl hOne,le_rfl,increment_fetch,?_,?_,?_,
    body_invariant initial s N source output j c hInv hj hCounter hSeparate hWords⟩
  · exact (body_indices s 1 (by decide) (by decide)).trans hCounter
  · exact (body_indices s 0 (by decide) (by decide)).trans hLimit
  · exact (body_indices s 2 (by decide) (by decide)).trans hOne

theorem antipodalProgram_correct (N source output : ℕ) (c : ℕ → ℂ)
    (hSeparate : source+2*N ≤ output ∨ output+2*N ≤ source) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = N)
    (hSource : s.indices 15 = source) (hOutput : s.indices 16 = output)
    (hWords : ∀ i < N, readComplex s.memory source i = c i) :
    ∃ steps final, execute antipodalProgram steps s = some final ∧ Halted antipodalProgram final ∧
      final.pc = 20 ∧ steps ≤ 13*N+8 ∧ final.indices 0 = N ∧ final.indices 1 = N ∧
      final.registers 0 = (-1 : ℝ)^N ∧ final.registers 1 = -1 ∧
      (∀ i < N, readComplex final.memory output i = c i*((-1 : ℂ)^i)) ∧
      (∀ x, x < output ∨ output+2*N ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 6 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 4 ≤ r → final.registers r = s.registers r) := by
  have hInit := ready_invariant s source output c hSource hOutput
  obtain ⟨t,final,he,hpcFinal,hCounter,hLimit,hOne,hInv,ht⟩ :=
    countedLoop_execution_at antipodalProgram 1 0 2 7 8 20 N 11
      (by decide) (by decide) guard_fetch (AntipodalInvariant s source output c)
      (by
        intro j current hj _ hc hl ho hCurrent
        exact body_execution s current N source output j c hCurrent hj hc hl ho hSeparate hWords)
      N 0 (ready s) (by omega) rfl (by simp [ready]) (by simpa [ready] using hCount)
      (by simp [ready]) hInit
  have hTrace : execute antipodalProgram (7+t) s = some final := by
    rw [execute_add,NLAPolynomialAntipodalMachine.setup_execute s hpc,Option.bind_some]; exact he
  have hHalt : Halted antipodalProgram final := by
    change antipodalProgram[final.pc]? = some .halt
    rw [hpcFinal]; exact halt_fetch
  exact ⟨7+t,final,hTrace,hHalt,hpcFinal,by omega,hLimit,hCounter,hInv.sign,hInv.negativeOne,
    hInv.coefficients,hInv.memory,hInv.indices,hInv.registers⟩

theorem antipodalProgram_in_caller (before after : Program) (stop : Instruction)
    (N source output : ℕ) (c : ℕ → ℂ)
    (hSeparate : source+2*N ≤ output ∨ output+2*N ≤ source) (s : MachineState)
    (hpc : s.pc = before.length) (hCount : s.indices 0 = N)
    (hSource : s.indices 15 = source) (hOutput : s.indices 16 = output)
    (hWords : ∀ i < N, readComplex s.memory source i = c i) :
    ∃ steps final, execute (embedProgram before antipodalProgram after stop) steps s = some final ∧
      (embedProgram before antipodalProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+20 ∧ steps ≤ 13*N+8 ∧ final.indices 0 = N ∧ final.indices 1 = N ∧
      final.registers 0 = (-1 : ℝ)^N ∧ final.registers 1 = -1 ∧
      (∀ i < N, readComplex final.memory output i = c i*((-1 : ℂ)^i)) ∧
      (∀ x, x < output ∨ output+2*N ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 6 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 4 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨t,final,hRun,hHalt,hPc,hClock,hLimit,hCounter,hSign,hNeg,hWordsOut,hMemory,hIndices,hRegisters⟩ :=
    antipodalProgram_correct N source output c hSeparate {s with pc := 0} rfl hCount hSource hOutput hWords
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before antipodalProgram after stop t {s with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨t,relocateState before.length final,hAll,
    embedProgram_halt_target before antipodalProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hClock,hLimit,hCounter,hSign,hNeg,hWordsOut,hMemory,hIndices,hRegisters⟩

end NLAPolynomialAntipodalLoop
end
