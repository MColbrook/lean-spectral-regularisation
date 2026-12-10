module

/- Counted ordinary differentiation, including zero-count input and charged
   output-count conversion. No derivative coefficient table is assumed. -/
public import SpectralRegularisation.Implementation.PolynomialDerivativeMachineWork
public import SpectralRegularisation.Implementation.PolynomialProductTreeLeafLoopWork

@[expose] public section

noncomputable section
namespace NLAPolynomialDerivativeLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAPolynomialDerivativeMachine Polynomial

structure DerivativeInvariant (initial : MachineState) (source output : ℕ)
    (c : ℕ → ℂ) (j : ℕ) (s : MachineState) : Prop where
  position : 1 ≤ j
  sourceCursor : s.indices 4 = source+2*j
  destinationCursor : s.indices 5 = output+2*(j-1)
  coefficients : ∀ i < j-1, readComplex s.memory output i = c (i+1)*((i+1 : ℕ) : ℂ)
  memory : ∀ x, x < output ∨ output+2*(j-1) ≤ x → s.memory x = initial.memory x
  indices : ∀ r, 7 ≤ r → s.indices r = initial.indices r
  registers : ∀ r, 3 ≤ r → s.registers r = initial.registers r

theorem inputCoefficient_value (initial s : MachineState) (N source output j : ℕ) (c : ℕ → ℂ)
    (hInv : DerivativeInvariant initial source output c j s) (hj : j < N)
    (hSeparate : source+2*N ≤ output ∨ output+2*(N-1) ≤ source)
    (hWords : ∀ i < N, readComplex initial.memory source i = c i) : inputCoefficient s = c j := by
  have hInput : inputCoefficient s = readComplex s.memory source j := by
    simp only [inputCoefficient,hInv.sourceCursor,readComplex]
  rw [hInput]
  have hWord : readComplex s.memory source j = readComplex initial.memory source j := by
    apply Complex.ext
    · apply hInv.memory
      rcases hSeparate with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · apply hInv.memory
      rcases hSeparate with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  exact hWord.trans (hWords j hj)

theorem body_invariant (initial s : MachineState) (N source output j : ℕ) (c : ℕ → ℂ)
    (hInv : DerivativeInvariant initial source output c j s) (hj : j < N)
    (hCounter : s.indices 1 = j)
    (hSeparate : source+2*N ≤ output ∨ output+2*(N-1) ≤ source)
    (hWords : ∀ i < N, readComplex initial.memory source i = c i) :
    DerivativeInvariant initial source output c (j+1) (countedLoopBump (bodyResult s) 1 2 6) := by
  have hPoint := inputCoefficient_value initial s N source output j c hInv hj hSeparate hWords
  have hNew : readComplex (bodyResult s).memory output (j-1) = c j*(j : ℂ) := by
    have h := body_value s
    rw [hInv.destinationCursor,hPoint,hCounter] at h
    simpa only [readComplex,Nat.mul_zero,Nat.add_zero] using h
  have hFrame := body_memory s
  rw [hInv.destinationCursor] at hFrame
  have hPos := hInv.position
  have hEnd : output+2*(j-1)+2 = output+2*j := by omega
  refine {
    position := by omega
    sourceCursor := ?_
    destinationCursor := ?_
    coefficients := ?_
    memory := ?_
    indices := ?_
    registers := ?_ }
  · simp only [countedLoopBump,bodyResult,stored,fields,loaded,Function.update_apply]
    norm_num
    rw [hInv.sourceCursor]
    ring
  · simp only [countedLoopBump,bodyResult,stored,fields,loaded,Function.update_apply]
    norm_num
    rw [hInv.destinationCursor]
    omega
  · intro i hi
    change readComplex (bodyResult s).memory output i = _
    by_cases hOld : i < j-1
    · have hLow : ∀ x, x < output+2*(j-1) → (bodyResult s).memory x = s.memory x :=
        fun x hx => hFrame x (Or.inl hx)
      exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory (bodyResult s).memory
        output (j-1) (output+2*(j-1)) hLow le_rfl i hOld).trans (hInv.coefficients i hOld)
    · have hij : i = j-1 := by omega
      subst i
      simpa only [Nat.sub_add_cancel hPos] using hNew
  · intro x hx
    change (bodyResult s).memory x = initial.memory x
    have hNext : (j+1)-1 = j := by omega
    rw [hNext] at hx
    exact (hFrame x (by rw [hEnd];rcases hx with h|h;exact Or.inl (by omega);exact Or.inr h)).trans
      (hInv.memory x (by rcases hx with h|h;exact Or.inl h;exact Or.inr (by omega)))
  · intro r hr
    have hBump : (countedLoopBump (bodyResult s) 1 2 6).indices r = (bodyResult s).indices r := by
      simp [countedLoopBump,Function.update_of_ne (by omega : r ≠ 1)]
    exact hBump.trans ((body_indices s r (by omega) (by omega)).trans (hInv.indices r hr))
  · intro r hr
    exact (body_registers s r hr).trans (hInv.registers r hr)

theorem ready_invariant (s : MachineState) (source output : ℕ) (c : ℕ → ℂ)
    (hSource : s.indices 15 = source) (hOutput : s.indices 16 = output) :
    DerivativeInvariant s source output c 1 (ready s) := by
  refine {
    position := by decide
    sourceCursor := by simp [ready,hSource]
    destinationCursor := by simp [ready,hOutput]
    coefficients := by intro i hi;omega
    memory := by intro x hx;rfl
    indices := ?_
    registers := by intro r hr;rfl }
  intro r hr
  simp [ready,Function.update_of_ne (by omega : r ≠ 1),Function.update_of_ne (by omega : r ≠ 2),
    Function.update_of_ne (by omega : r ≠ 3),Function.update_of_ne (by omega : r ≠ 6),
    Function.update_of_ne (by omega : r ≠ 4),Function.update_of_ne (by omega : r ≠ 5)]

theorem body_execution (initial s : MachineState) (N source output j : ℕ) (c : ℕ → ℂ)
    (hInv : DerivativeInvariant initial source output c j s) (hj : j < N)
    (hCounter : s.indices 1 = j) (hLimit : s.indices 0 = N) (hOne : s.indices 2 = 1)
    (hSeparate : source+2*N ≤ output ∨ output+2*(N-1) ≤ source)
    (hWords : ∀ i < N, readComplex initial.memory source i = c i) :
    ∃ steps final, execute derivativeProgram steps {s with pc := 7} = some final ∧ steps ≤ 11 ∧
      derivativeProgram[final.pc]? = some (.indexAdd 1 1 2 6) ∧
      final.indices 1 = j ∧ final.indices 0 = N ∧ final.indices 2 = 1 ∧
      DerivativeInvariant initial source output c (j+1) (countedLoopBump final 1 2 6) := by
  refine ⟨11,bodyResult s,body_execute {s with pc := 7} rfl hOne,le_rfl,increment_fetch,?_,?_,?_,
    body_invariant initial s N source output j c hInv hj hCounter hSeparate hWords⟩
  · exact (body_indices s 1 (by decide) (by decide)).trans hCounter
  · exact (body_indices s 0 (by decide) (by decide)).trans hLimit
  · exact (body_indices s 2 (by decide) (by decide)).trans hOne

theorem positive_execution (N source output : ℕ) (c : ℕ → ℂ) (hN : 1 ≤ N)
    (hSeparate : source+2*N ≤ output ∨ output+2*(N-1) ≤ source) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = N)
    (hSource : s.indices 15 = source) (hOutput : s.indices 16 = output)
    (hWords : ∀ i < N, readComplex s.memory source i = c i) :
    ∃ steps final, execute derivativeProgram steps s = some final ∧ Halted derivativeProgram final ∧
      final.pc = 20 ∧ steps ≤ 13*(N-1)+8 ∧ final.indices 0 = N-1 ∧
      (∀ i < N-1, readComplex final.memory output i = c (i+1)*((i+1 : ℕ) : ℂ)) ∧
      (∀ x, x < output ∨ output+2*(N-1) ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 7 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 3 ≤ r → final.registers r = s.registers r) := by
  have hInit := ready_invariant s source output c hSource hOutput
  obtain ⟨t,atCount,he,hpcCount,hCounter,hLimit,hOne,hInv,ht⟩ :=
    countedLoop_execution_at derivativeProgram 1 0 2 6 7 19 N 11
      (by decide) (by decide) guard_fetch (DerivativeInvariant s source output c)
      (by
        intro j current hj _ hc hl ho hCurrent
        exact body_execution s current N source output j c hCurrent hj hc hl ho hSeparate hWords)
      (N-1) 1 (ready s) (by omega) rfl (by simp [ready]) (by simpa [ready] using hCount)
      (by simp [ready]) hInit
  have hTrace : execute derivativeProgram (6+t+1) s = some (converted atCount) := by
    rw [execute_add,execute_add,NLAPolynomialDerivativeMachine.setup_execute s hpc,
      Option.bind_some,he,Option.bind_some,count_execute atCount hpcCount]
  refine ⟨6+t+1,converted atCount,hTrace,halt_fetch,rfl,by omega,?_,hInv.coefficients,
    hInv.memory,?_,hInv.registers⟩
  · simp [converted,hLimit,hOne]
  · intro r hr
    exact (show (converted atCount).indices r = atCount.indices r by
      simp [converted,Function.update_of_ne (by omega : r ≠ 0)]).trans (hInv.indices r hr)

theorem zero_execution (source output : ℕ) (c : ℕ → ℂ) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = 0)
    (hSource : s.indices 15 = source) (hOutput : s.indices 16 = output) :
    ∃ steps final, execute derivativeProgram steps s = some final ∧ Halted derivativeProgram final ∧
      final.pc = 20 ∧ steps ≤ 13*(0-1)+8 ∧ final.indices 0 = 0-1 ∧
      (∀ i < 0-1, readComplex final.memory output i = c (i+1)*((i+1 : ℕ) : ℂ)) ∧
      (∀ x, x < output ∨ output+2*(0-1) ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 7 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 3 ≤ r → final.registers r = s.registers r) := by
  let atCount : MachineState := {ready s with pc := 19}
  have hGuard : execute derivativeProgram 1 (ready s) = some atCount := by
    simp [execute,step,ready,derivativeProgram,atCount,hCount]
  have hTrace : execute derivativeProgram (6+1+1) s = some (converted atCount) := by
    rw [execute_add,execute_add,NLAPolynomialDerivativeMachine.setup_execute s hpc,
      Option.bind_some,hGuard,Option.bind_some,count_execute atCount rfl]
  have hInv := ready_invariant s source output c hSource hOutput
  refine ⟨8,converted atCount,hTrace,halt_fetch,rfl,by decide,?_,?_,?_,?_,?_⟩
  · simp [converted,atCount,ready,hCount]
  · intro i hi;omega
  · intro x hx;rfl
  · intro r hr
    exact (show (converted atCount).indices r = (ready s).indices r by
      simp [converted,atCount,Function.update_of_ne (by omega : r ≠ 0)]).trans (hInv.indices r hr)
  · intro r hr;rfl

theorem derivativeProgram_correct (N source output : ℕ) (c : ℕ → ℂ)
    (hSeparate : source+2*N ≤ output ∨ output+2*(N-1) ≤ source) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = N)
    (hSource : s.indices 15 = source) (hOutput : s.indices 16 = output)
    (hWords : ∀ i < N, readComplex s.memory source i = c i) :
    ∃ steps final, execute derivativeProgram steps s = some final ∧ Halted derivativeProgram final ∧
      final.pc = 20 ∧ steps ≤ 13*(N-1)+8 ∧ final.indices 0 = N-1 ∧
      (∀ i < N-1, readComplex final.memory output i = c (i+1)*((i+1 : ℕ) : ℂ)) ∧
      (∀ x, x < output ∨ output+2*(N-1) ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 7 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 3 ≤ r → final.registers r = s.registers r) := by
  by_cases hN : N = 0
  · simpa only [hN] using zero_execution source output c s hpc (hCount.trans hN) hSource hOutput
  · exact positive_execution N source output c (by omega) hSeparate s hpc hCount hSource hOutput hWords

end NLAPolynomialDerivativeLoop
