module

public import SpectralRegularisation.Implementation.PolynomialEvenScaleMachineWork

@[expose] public section

noncomputable section
namespace NLAPolynomialEvenScaleLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAPolynomialEvenScaleMachine

structure EvenScaleInvariant (initial : MachineState) (source output : ℕ)
    (c : ℕ → ℂ) (scale : ℝ) (j : ℕ) (s : MachineState) : Prop where
  sourceCursor : s.indices 5 = source+4*j
  destinationCursor : s.indices 6 = output+2*j
  sourceStride : s.indices 3 = 4
  destinationStride : s.indices 4 = 2
  coefficients : ∀ i < j, readComplex s.memory output i = c i*(scale : ℂ)
  memory : ∀ x, x < output ∨ output+2*j ≤ x → s.memory x = initial.memory x
  indices : ∀ r, 8 ≤ r → s.indices r = initial.indices r
  registers : ∀ r, 2 ≤ r → s.registers r = initial.registers r
  scaling : s.registers 32 = scale

theorem inputCoefficient_value (initial s : MachineState) (N source output j : ℕ)
    (c : ℕ → ℂ) (scale : ℝ) (hInv : EvenScaleInvariant initial source output c scale j s)
    (hj : j < N) (hSeparate : source+4*N ≤ output ∨ output+2*N ≤ source)
    (hWords : ∀ i < N, readComplex initial.memory source (2*i) = c i) : inputCoefficient s = c j := by
  have hInput : inputCoefficient s = readComplex s.memory source (2*j) := by
    simp only [inputCoefficient,hInv.sourceCursor,readComplex]
    congr 2 <;> omega
  rw [hInput]
  have hWord : readComplex s.memory source (2*j) = readComplex initial.memory source (2*j) := by
    apply Complex.ext
    · apply hInv.memory; rcases hSeparate with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · apply hInv.memory; rcases hSeparate with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  exact hWord.trans (hWords j hj)

theorem body_invariant (initial s : MachineState) (N source output j : ℕ)
    (c : ℕ → ℂ) (scale : ℝ) (hInv : EvenScaleInvariant initial source output c scale j s)
    (hj : j < N) (hCounter : s.indices 1 = j)
    (hSeparate : source+4*N ≤ output ∨ output+2*N ≤ source)
    (hWords : ∀ i < N, readComplex initial.memory source (2*i) = c i) :
    EvenScaleInvariant initial source output c scale (j+1) (countedLoopBump (bodyResult s) 1 2 6) := by
  have hPoint := inputCoefficient_value initial s N source output j c scale hInv hj hSeparate hWords
  have hNew : readComplex (bodyResult s).memory output j = c j*(scale : ℂ) := by
    have h := body_value s
    rw [hInv.destinationCursor,hPoint,hInv.scaling] at h
    simpa [readComplex] using h
  have hFrame := body_memory s
  rw [hInv.destinationCursor] at hFrame
  refine {
    sourceCursor := ?_
    destinationCursor := ?_
    sourceStride := ?_
    destinationStride := ?_
    coefficients := ?_
    memory := ?_
    indices := ?_
    registers := ?_
    scaling := ?_ }
  · simp only [countedLoopBump,bodyResult,advanced,stored,fields,loaded,Function.update_apply]
    norm_num
    rw [hInv.sourceCursor]
    ring
  · simp only [countedLoopBump,bodyResult,advanced,stored,fields,loaded,Function.update_apply]
    norm_num
    rw [hInv.destinationCursor]
    ring
  · change (bodyResult s).indices 3 = 4
    exact (body_indices s 3 (by decide) (by decide) (by decide)).trans hInv.sourceStride
  · change (bodyResult s).indices 4 = 2
    exact (body_indices s 4 (by decide) (by decide) (by decide)).trans hInv.destinationStride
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
    have hBump : (countedLoopBump (bodyResult s) 1 2 6).indices r = (bodyResult s).indices r := by
      simp [countedLoopBump,Function.update_of_ne (by omega : r ≠ 1)]
    exact hBump.trans ((body_indices s r (by omega) (by omega) (by omega)).trans (hInv.indices r hr))
  · intro r hr; exact (body_registers s r hr).trans (hInv.registers r hr)
  · exact (body_registers s 32 (by decide)).trans hInv.scaling

theorem ready_invariant (s : MachineState) (source output : ℕ) (c : ℕ → ℂ) (scale : ℝ)
    (hSource : s.indices 15 = source) (hOutput : s.indices 16 = output) (hScale : s.registers 32 = scale) :
    EvenScaleInvariant s source output c scale 0 (ready s) := by
  refine {
    sourceCursor := by simp [ready,hSource]
    destinationCursor := by simp [ready,hOutput]
    sourceStride := by simp [ready]
    destinationStride := by simp [ready]
    coefficients := by intro i hi; omega
    memory := by intro x hx; rfl
    indices := ?_
    registers := by intro r hr; rfl
    scaling := hScale }
  intro r hr
  simp [ready,Function.update_of_ne (by omega : r ≠ 1),Function.update_of_ne (by omega : r ≠ 2),
    Function.update_of_ne (by omega : r ≠ 3),Function.update_of_ne (by omega : r ≠ 4),
    Function.update_of_ne (by omega : r ≠ 5),Function.update_of_ne (by omega : r ≠ 6)]

theorem body_execution (initial s : MachineState) (N source output j : ℕ)
    (c : ℕ → ℂ) (scale : ℝ) (hInv : EvenScaleInvariant initial source output c scale j s)
    (hj : j < N) (hCounter : s.indices 1 = j) (hLimit : s.indices 0 = N) (hOne : s.indices 2 = 1)
    (hSeparate : source+4*N ≤ output ∨ output+2*N ≤ source)
    (hWords : ∀ i < N, readComplex initial.memory source (2*i) = c i) :
    ∃ steps final, execute evenScaleProgram steps {s with pc := 7} = some final ∧ steps ≤ 10 ∧
      evenScaleProgram[final.pc]? = some (.indexAdd 1 1 2 6) ∧
      final.indices 1 = j ∧ final.indices 0 = N ∧ final.indices 2 = 1 ∧
      EvenScaleInvariant initial source output c scale (j+1) (countedLoopBump final 1 2 6) := by
  refine ⟨10,bodyResult s,body_execute {s with pc := 7} rfl hOne hInv.sourceStride hInv.destinationStride,
    le_rfl,increment_fetch,?_,?_,?_,body_invariant initial s N source output j c scale hInv hj hCounter hSeparate hWords⟩
  · exact (body_indices s 1 (by decide) (by decide) (by decide)).trans hCounter
  · exact (body_indices s 0 (by decide) (by decide) (by decide)).trans hLimit
  · exact (body_indices s 2 (by decide) (by decide) (by decide)).trans hOne

theorem evenScaleProgram_correct (N source output : ℕ) (c : ℕ → ℂ) (scale : ℝ)
    (hSeparate : source+4*N ≤ output ∨ output+2*N ≤ source) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = N)
    (hSource : s.indices 15 = source) (hOutput : s.indices 16 = output) (hScale : s.registers 32 = scale)
    (hWords : ∀ i < N, readComplex s.memory source (2*i) = c i) :
    ∃ steps final, execute evenScaleProgram steps s = some final ∧ Halted evenScaleProgram final ∧
      final.pc = 18 ∧ steps ≤ 12*N+7 ∧ final.indices 0 = N ∧ final.indices 1 = N ∧
      (∀ i < N, readComplex final.memory output i = c i*(scale : ℂ)) ∧
      (∀ x, x < output ∨ output+2*N ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 8 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 2 ≤ r → final.registers r = s.registers r) := by
  have hInit := ready_invariant s source output c scale hSource hOutput hScale
  obtain ⟨t,final,he,hpcFinal,hCounter,hLimit,hOne,hInv,ht⟩ :=
    countedLoop_execution_at evenScaleProgram 1 0 2 6 7 18 N 10
      (by decide) (by decide) guard_fetch (EvenScaleInvariant s source output c scale)
      (by
        intro j current hj _ hc hl ho hCurrent
        exact body_execution s current N source output j c scale hCurrent hj hc hl ho hSeparate hWords)
      N 0 (ready s) (by omega) rfl (by simp [ready]) (by simpa [ready] using hCount)
      (by simp [ready]) hInit
  have hTrace : execute evenScaleProgram (6+t) s = some final := by
    rw [execute_add,NLAPolynomialEvenScaleMachine.setup_execute s hpc,Option.bind_some]; exact he
  have hHalt : Halted evenScaleProgram final := by
    change evenScaleProgram[final.pc]? = some .halt
    rw [hpcFinal]; exact halt_fetch
  exact ⟨6+t,final,hTrace,hHalt,hpcFinal,by omega,hLimit,hCounter,
    hInv.coefficients,hInv.memory,hInv.indices,hInv.registers⟩

theorem evenScaleProgram_in_caller (before after : Program) (stop : Instruction)
    (N source output : ℕ) (c : ℕ → ℂ) (scale : ℝ)
    (hSeparate : source+4*N ≤ output ∨ output+2*N ≤ source) (s : MachineState)
    (hpc : s.pc = before.length) (hCount : s.indices 0 = N)
    (hSource : s.indices 15 = source) (hOutput : s.indices 16 = output) (hScale : s.registers 32 = scale)
    (hWords : ∀ i < N, readComplex s.memory source (2*i) = c i) :
    ∃ steps final, execute (embedProgram before evenScaleProgram after stop) steps s = some final ∧
      (embedProgram before evenScaleProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+18 ∧ steps ≤ 12*N+7 ∧ final.indices 0 = N ∧ final.indices 1 = N ∧
      (∀ i < N, readComplex final.memory output i = c i*(scale : ℂ)) ∧
      (∀ x, x < output ∨ output+2*N ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 8 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 2 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨t,final,hRun,hHalt,hPc,hClock,hLimit,hCounter,hWordsOut,hMemory,hIndices,hRegisters⟩ :=
    evenScaleProgram_correct N source output c scale hSeparate {s with pc := 0} rfl hCount hSource hOutput hScale hWords
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before evenScaleProgram after stop t {s with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨t,relocateState before.length final,hAll,
    embedProgram_halt_target before evenScaleProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hClock,hLimit,hCounter,hWordsOut,hMemory,hIndices,hRegisters⟩

end NLAPolynomialEvenScaleLoop
end
