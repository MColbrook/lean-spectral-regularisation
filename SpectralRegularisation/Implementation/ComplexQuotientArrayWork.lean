module

/- Complete actual quotient-array loop. Every denominator is checked from its
   original ordinary word; no prepared quotient array or execution is an input. -/
public import SpectralRegularisation.Implementation.ComplexQuotientArrayProgramWork

@[expose] public section

noncomputable section
namespace NLAComplexQuotientArray
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAComplexQuotientMachine NLAComplexQuotientArrayProgram

structure QuotientInvariant (initial : MachineState) (a b output : ℕ)
    (x y : ℕ → ℂ) (j : ℕ) (s : MachineState) : Prop where
  numeratorCursor : s.indices 2744 = a+2*j
  denominatorCursor : s.indices 2745 = b+2*j
  outputCursor : s.indices 2746 = output+2*j
  doubleStep : s.indices 2743 = 2
  values : ∀ i < j, readComplex s.memory output i = x i/y i
  memory : ∀ z, z < output ∨ output+2*j ≤ z → s.memory z = initial.memory z
  indices : ∀ r, 2750 ≤ r → s.indices r = initial.indices r
  registers : ∀ r, 8 ≤ r → s.registers r = initial.registers r

theorem source_value (initial s : MachineState) (a b output N j base : ℕ)
    (x y words : ℕ → ℂ) (hInv : QuotientInvariant initial a b output x y j s) (hj : j < N)
    (hSeparate : base+2*N ≤ output ∨ output+2*N ≤ base)
    (hWords : ∀ i < N, readComplex initial.memory base i = words i) :
    readComplex s.memory (base+2*j) 0 = words j := by
  have hRead : readComplex s.memory base j = readComplex initial.memory base j := by
    apply Complex.ext
    · apply hInv.memory
      rcases hSeparate with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · apply hInv.memory
      rcases hSeparate with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  simpa only [readComplex,Nat.mul_zero,Nat.add_zero] using hRead.trans (hWords j hj)

theorem argument_indices (s : MachineState) :
    ∀ r, 2740 ≤ r → (argumentState s).indices r = s.indices r := by
  intro r hr
  apply run_index_outside
  simp [arguments,destination]
  omega

theorem body_execution (initial s : MachineState) (N a b output j : ℕ) (x y : ℕ → ℂ)
    (hInv : QuotientInvariant initial a b output x y j s) (hj : j < N)
    (hCounter : s.indices 2740 = j) (hLimit : s.indices 2741 = N) (hOne : s.indices 2742 = 1)
    (hSeparateA : a+2*N ≤ output ∨ output+2*N ≤ a)
    (hSeparateB : b+2*N ≤ output ∨ output+2*N ≤ b)
    (hX : ∀ i < N, readComplex initial.memory a i = x i)
    (hY : ∀ i < N, readComplex initial.memory b i = y i) (hDen : ∀ i < N, y i ≠ 0) :
    ∃ ticks final, execute arrayProgram ticks {s with pc := 9} = some final ∧ ticks ≤ 29 ∧
      arrayProgram[final.pc]? = some (.indexAdd 2740 2740 2742 8) ∧
      final.indices 2740 = j ∧ final.indices 2741 = N ∧ final.indices 2742 = 1 ∧
      QuotientInvariant initial a b output x y (j+1) (countedLoopBump final 2740 2742 8) := by
  have hx := source_value initial s a b output N j a x y x hInv hj hSeparateA hX
  have hy := source_value initial s a b output N j b x y y hInv hj hSeparateB hY
  have hNumerator : numerator (argumentState {s with pc := 9}) = x j := by
    simpa [numerator,argumentState,run,arguments,applyAssignment,destination,value,
      hInv.numeratorCursor] using hx
  have hDenominator : denominator (argumentState {s with pc := 9}) = y j := by
    simpa [denominator,argumentState,run,arguments,applyAssignment,destination,value,
      hInv.denominatorCursor] using hy
  have hOutput : (argumentState {s with pc := 9}).indices 17 = output+2*j := by
    simp [argumentState,run,arguments,applyAssignment,destination,value,hInv.outputCursor]
  have hpcArgument : (argumentState {s with pc := 9}).pc = 13 := by
    rw [argumentState,run_pc]
    rfl
  obtain ⟨result,hQuotient,hp,hw,hm,hi,hr⟩ := quotient_execute (argumentState {s with pc := 9})
    hpcArgument (by rw [hDenominator];exact hDen j hj)
  rw [hNumerator,hDenominator,hOutput] at hw
  rw [hOutput] at hm
  have hMeta : ∀ r, 2740 ≤ r → result.indices r = s.indices r := by
    intro r hr'
    exact (hi r (by omega)).trans (argument_indices _ r hr')
  have hReals : ∀ r, 8 ≤ r → result.registers r = s.registers r := by
    intro r hr'
    exact (hr r hr').trans (congrFun (run_reals arguments {s with pc := 9}) r)
  have hMemory : ∀ z, z < output+2*j ∨ output+2*j+2 ≤ z → result.memory z = s.memory z := by
    intro z hz
    exact (hm z hz).trans (congrFun (run_memory arguments {s with pc := 9}) z)
  have hValue : readComplex result.memory output j = x j/y j := by
    simpa only [readComplex,Nat.mul_zero,Nat.add_zero] using hw
  let final := advanced result
  have hTrace : execute arrayProgram (4+(22+3)) {s with pc := 9} = some final := by
    rw [execute_add,arguments_execute _ rfl,Option.bind_some,execute_add,hQuotient,Option.bind_some]
    exact advance_execute result hp
  have hNewInv : QuotientInvariant initial a b output x y (j+1)
      (countedLoopBump final 2740 2742 8) := by
    refine {
      numeratorCursor := ?_
      denominatorCursor := ?_
      outputCursor := ?_
      doubleStep := ?_
      values := ?_
      memory := ?_
      indices := ?_
      registers := ?_ }
    · simp [final,advanced,countedLoopBump,hMeta 2744 (by decide),hMeta 2743 (by decide),
        hInv.numeratorCursor,hInv.doubleStep]
      omega
    · simp [final,advanced,countedLoopBump,hMeta 2745 (by decide),hMeta 2743 (by decide),
        hInv.denominatorCursor,hInv.doubleStep]
      omega
    · simp [final,advanced,countedLoopBump,hMeta 2746 (by decide),hMeta 2743 (by decide),
        hInv.outputCursor,hInv.doubleStep]
      omega
    · simpa [final,advanced,countedLoopBump] using (hMeta 2743 (by decide)).trans hInv.doubleStep
    · intro i hi'
      change readComplex result.memory output i = _
      by_cases hij : i < j
      · exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory result.memory
          output j (output+2*j) (fun z hz => hMemory z (Or.inl hz)) le_rfl i hij).trans
            (hInv.values i hij)
      · have heq : i=j := by omega
        simpa only [heq] using hValue
    · intro z hz
      change result.memory z = initial.memory z
      exact (hMemory z (by rcases hz with h|h;exact Or.inl (by omega);exact Or.inr (by omega))).trans
        (hInv.memory z (by rcases hz with h|h;exact Or.inl h;exact Or.inr (by omega)))
    · intro r hr'
      exact (show (countedLoopBump final 2740 2742 8).indices r = result.indices r by
        simp [final,advanced,countedLoopBump,Function.update_of_ne (by omega : r ≠ 2740),
          Function.update_of_ne (by omega : r ≠ 2744),Function.update_of_ne (by omega : r ≠ 2745),
          Function.update_of_ne (by omega : r ≠ 2746)]).trans
            ((hMeta r (by omega)).trans (hInv.indices r hr'))
    · intro r hr'
      exact (hReals r hr').trans (hInv.registers r hr')
  refine ⟨29,final,hTrace,le_rfl,increment_fetch,?_,?_,?_,hNewInv⟩
  · simpa [final,advanced] using (hMeta 2740 (by decide)).trans hCounter
  · simpa [final,advanced] using (hMeta 2741 (by decide)).trans hLimit
  · simpa [final,advanced] using (hMeta 2742 (by decide)).trans hOne

theorem ready_invariant (s : MachineState) (a b output : ℕ) (x y : ℕ → ℂ)
    (hA : s.indices 15 = a) (hB : s.indices 16 = b) (hOutput : s.indices 17 = output) :
    QuotientInvariant s a b output x y 0 (ready s) := by
  refine {
    numeratorCursor := by simp [ready,run,setupAssignments,applyAssignment,destination,value,hA]
    denominatorCursor := by simp [ready,run,setupAssignments,applyAssignment,destination,value,hB]
    outputCursor := by simp [ready,run,setupAssignments,applyAssignment,destination,value,hOutput]
    doubleStep := by simp [ready,run,setupAssignments,applyAssignment,destination,value]
    values := by intro i hi;omega
    memory := by intro z hz;exact congrFun (run_memory setupAssignments s) z
    indices := ?_
    registers := by intro r hr;exact congrFun (run_reals setupAssignments s) r }
  intro r hr
  apply run_index_outside
  simp [setupAssignments,destination]
  omega

theorem arrayProgram_correct (N a b output : ℕ) (x y : ℕ → ℂ)
    (hSeparateA : a+2*N ≤ output ∨ output+2*N ≤ a)
    (hSeparateB : b+2*N ≤ output ∨ output+2*N ≤ b)
    (hDen : ∀ i < N, y i ≠ 0) (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 0 = N) (hA : s.indices 15 = a) (hB : s.indices 16 = b)
    (hOutput : s.indices 17 = output)
    (hX : ∀ i < N, readComplex s.memory a i = x i)
    (hY : ∀ i < N, readComplex s.memory b i = y i) :
    ∃ ticks final, execute arrayProgram ticks s = some final ∧ Halted arrayProgram final ∧
      ticks ≤ 31*N+9 ∧ final.pc = 39 ∧ final.indices 2740 = N ∧
      (∀ i < N, readComplex final.memory output i = x i/y i) ∧
      (∀ z, z < output ∨ output+2*N ≤ z → final.memory z = s.memory z) ∧
      (∀ r, 2750 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 8 ≤ r → final.registers r = s.registers r) := by
  have hInit := ready_invariant s a b output x y hA hB hOutput
  obtain ⟨ticks,final,he,hp,hCounter,hLimit,hOne,hInv,ht⟩ :=
    countedLoop_execution_at arrayProgram 2740 2741 2742 8 9 39 N 29
      (by decide) (by decide) guard_fetch (QuotientInvariant s a b output x y)
      (by
        intro j current hj _ hc hl ho hCurrent
        exact body_execution s current N a b output j x y hCurrent hj hc hl ho
          hSeparateA hSeparateB hX hY hDen)
      N 0 (ready s) (by omega)
      (by rw [ready,run_pc,hpc];rfl)
      (by simp [ready,run,setupAssignments,applyAssignment,destination,value])
      (by simpa [ready,run,setupAssignments,applyAssignment,destination,value] using hN)
      (by simp [ready,run,setupAssignments,applyAssignment,destination,value]) hInit
  have hTrace : execute arrayProgram (8+ticks) s = some final := by
    rw [execute_add,NLAComplexQuotientArrayProgram.setup_execute s hpc,Option.bind_some]
    exact he
  have hHalt : Halted arrayProgram final := by
    change arrayProgram[final.pc]? = some .halt
    rw [hp]
    exact NLAComplexQuotientArrayProgram.halt_fetch
  exact ⟨8+ticks,final,hTrace,hHalt,by omega,hp,hCounter,hInv.values,hInv.memory,hInv.indices,hInv.registers⟩

theorem arrayProgram_in_caller (before after : Program) (stop : Instruction)
    (N a b output : ℕ) (x y : ℕ → ℂ)
    (hSeparateA : a+2*N ≤ output ∨ output+2*N ≤ a)
    (hSeparateB : b+2*N ≤ output ∨ output+2*N ≤ b)
    (hDen : ∀ i < N, y i ≠ 0) (s : MachineState) (hpc : s.pc = before.length)
    (hN : s.indices 0 = N) (hA : s.indices 15 = a) (hB : s.indices 16 = b)
    (hOutput : s.indices 17 = output)
    (hX : ∀ i < N, readComplex s.memory a i = x i)
    (hY : ∀ i < N, readComplex s.memory b i = y i) :
    ∃ ticks final, execute (embedProgram before arrayProgram after stop) ticks s = some final ∧
      (embedProgram before arrayProgram after stop)[final.pc]? = some stop ∧
      ticks ≤ 31*N+9 ∧ final.pc = before.length+39 ∧ final.indices 2740 = N ∧
      (∀ i < N, readComplex final.memory output i = x i/y i) ∧
      (∀ z, z < output ∨ output+2*N ≤ z → final.memory z = s.memory z) ∧
      (∀ r, 2750 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 8 ≤ r → final.registers r = s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨ticks,result,he,hh,ht,hp,hCount,hValues,hm,hi,hr⟩ :=
    arrayProgram_correct N a b output x y hSeparateA hSeparateB hDen initial rfl hN hA hB hOutput hX hY
  have hStart : relocateState before.length initial = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before arrayProgram after stop ticks initial result he
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before arrayProgram after stop result hh,ht,
    congrArg (before.length+·) hp,hCount,hValues,hm,hi,hr⟩

end NLAComplexQuotientArray
