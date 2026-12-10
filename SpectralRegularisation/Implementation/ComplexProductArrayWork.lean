module

public import SpectralRegularisation.Implementation.ComplexProductArrayProgramWork

@[expose] public section

noncomputable section
namespace NLAComplexProductArray
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAComplexProductMachine NLAComplexProductArrayProgram

structure ProductInvariant (initial : MachineState) (a b output : ℕ)
    (x y : ℕ → ℂ) (j : ℕ) (s : MachineState) : Prop where
  leftValueCursor : s.indices 42004 = a+2*j
  rightValueCursor : s.indices 42005 = b+2*j
  outputCursor : s.indices 42006 = output+2*j
  doubleStep : s.indices 42003 = 2
  values : ∀ i < j, readComplex s.memory output i = x i*y i
  memory : ∀ z, z < output ∨ output+2*j ≤ z → s.memory z = initial.memory z
  indices : ∀ r, 42010 ≤ r → s.indices r = initial.indices r
  registers : ∀ r, 8 ≤ r → s.registers r = initial.registers r

theorem source_value (initial s : MachineState) (a b output N j base : ℕ)
    (x y words : ℕ → ℂ) (hInv : ProductInvariant initial a b output x y j s) (hj : j < N)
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
    ∀ r, 42000 ≤ r → (argumentState s).indices r = s.indices r := by
  intro r hr
  apply run_index_outside
  simp [arguments,destination]
  omega

theorem body_execution (initial s : MachineState) (N a b output j : ℕ) (x y : ℕ → ℂ)
    (hInv : ProductInvariant initial a b output x y j s) (hj : j < N)
    (hCounter : s.indices 42000 = j) (hLimit : s.indices 42001 = N) (hOne : s.indices 42002 = 1)
    (hSeparateA : a+2*N ≤ output ∨ output+2*N ≤ a)
    (hSeparateB : b+2*N ≤ output ∨ output+2*N ≤ b)
    (hX : ∀ i < N, readComplex initial.memory a i = x i)
    (hY : ∀ i < N, readComplex initial.memory b i = y i) :
    ∃ ticks final, execute arrayProgram ticks {s with pc := 9} = some final ∧ ticks ≤ 24 ∧
      arrayProgram[final.pc]? = some (.indexAdd 42000 42000 42002 8) ∧
      final.indices 42000 = j ∧ final.indices 42001 = N ∧ final.indices 42002 = 1 ∧
      ProductInvariant initial a b output x y (j+1) (countedLoopBump final 42000 42002 8) := by
  have hx := source_value initial s a b output N j a x y x hInv hj hSeparateA hX
  have hy := source_value initial s a b output N j b x y y hInv hj hSeparateB hY
  have hNumerator : leftValue (argumentState {s with pc := 9}) = x j := by
    simpa [leftValue,argumentState,run,arguments,applyAssignment,destination,value,
      hInv.leftValueCursor] using hx
  have hDenominator : rightValue (argumentState {s with pc := 9}) = y j := by
    simpa [rightValue,argumentState,run,arguments,applyAssignment,destination,value,
      hInv.rightValueCursor] using hy
  have hOutput : (argumentState {s with pc := 9}).indices 17 = output+2*j := by
    simp [argumentState,run,arguments,applyAssignment,destination,value,hInv.outputCursor]
  have hpcArgument : (argumentState {s with pc := 9}).pc = 13 := by
    rw [argumentState,run_pc]
    rfl
  obtain ⟨result,hProduct,hp,hw,hm,hi,hr⟩ := product_execute (argumentState {s with pc := 9})
    hpcArgument
  rw [hNumerator,hDenominator,hOutput] at hw
  rw [hOutput] at hm
  have hMeta : ∀ r, 42000 ≤ r → result.indices r = s.indices r := by
    intro r hr'
    exact (hi r (by omega)).trans (argument_indices _ r hr')
  have hReals : ∀ r, 8 ≤ r → result.registers r = s.registers r := by
    intro r hr'
    exact (hr r hr').trans (congrFun (run_reals arguments {s with pc := 9}) r)
  have hMemory : ∀ z, z < output+2*j ∨ output+2*j+2 ≤ z → result.memory z = s.memory z := by
    intro z hz
    exact (hm z hz).trans (congrFun (run_memory arguments {s with pc := 9}) z)
  have hValue : readComplex result.memory output j = x j*y j := by
    simpa only [readComplex,Nat.mul_zero,Nat.add_zero] using hw
  let final := advanced result
  have hTrace : execute arrayProgram (4+(17+3)) {s with pc := 9} = some final := by
    rw [execute_add,arguments_execute _ rfl,Option.bind_some,execute_add,hProduct,Option.bind_some]
    exact advance_execute result hp
  have hNewInv : ProductInvariant initial a b output x y (j+1)
      (countedLoopBump final 42000 42002 8) := by
    refine {
      leftValueCursor := ?_
      rightValueCursor := ?_
      outputCursor := ?_
      doubleStep := ?_
      values := ?_
      memory := ?_
      indices := ?_
      registers := ?_ }
    · simp [final,advanced,countedLoopBump,hMeta 42004 (by decide),hMeta 42003 (by decide),
        hInv.leftValueCursor,hInv.doubleStep]
      omega
    · simp [final,advanced,countedLoopBump,hMeta 42005 (by decide),hMeta 42003 (by decide),
        hInv.rightValueCursor,hInv.doubleStep]
      omega
    · simp [final,advanced,countedLoopBump,hMeta 42006 (by decide),hMeta 42003 (by decide),
        hInv.outputCursor,hInv.doubleStep]
      omega
    · simpa [final,advanced,countedLoopBump] using (hMeta 42003 (by decide)).trans hInv.doubleStep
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
      exact (show (countedLoopBump final 42000 42002 8).indices r = result.indices r by
        simp [final,advanced,countedLoopBump,Function.update_of_ne (by omega : r ≠ 42000),
          Function.update_of_ne (by omega : r ≠ 42004),Function.update_of_ne (by omega : r ≠ 42005),
          Function.update_of_ne (by omega : r ≠ 42006)]).trans
            ((hMeta r (by omega)).trans (hInv.indices r hr'))
    · intro r hr'
      exact (hReals r hr').trans (hInv.registers r hr')
  refine ⟨24,final,hTrace,le_rfl,increment_fetch,?_,?_,?_,hNewInv⟩
  · simpa [final,advanced] using (hMeta 42000 (by decide)).trans hCounter
  · simpa [final,advanced] using (hMeta 42001 (by decide)).trans hLimit
  · simpa [final,advanced] using (hMeta 42002 (by decide)).trans hOne

theorem ready_invariant (s : MachineState) (a b output : ℕ) (x y : ℕ → ℂ)
    (hA : s.indices 15 = a) (hB : s.indices 16 = b) (hOutput : s.indices 17 = output) :
    ProductInvariant s a b output x y 0 (ready s) := by
  refine {
    leftValueCursor := by simp [ready,run,setupAssignments,applyAssignment,destination,value,hA]
    rightValueCursor := by simp [ready,run,setupAssignments,applyAssignment,destination,value,hB]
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
    (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 0 = N) (hA : s.indices 15 = a) (hB : s.indices 16 = b)
    (hOutput : s.indices 17 = output)
    (hX : ∀ i < N, readComplex s.memory a i = x i)
    (hY : ∀ i < N, readComplex s.memory b i = y i) :
    ∃ ticks final, execute arrayProgram ticks s = some final ∧ Halted arrayProgram final ∧
      ticks ≤ 26*N+9 ∧ final.pc = 34 ∧ final.indices 42000 = N ∧
      (∀ i < N, readComplex final.memory output i = x i*y i) ∧
      (∀ z, z < output ∨ output+2*N ≤ z → final.memory z = s.memory z) ∧
      (∀ r, 42010 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 8 ≤ r → final.registers r = s.registers r) := by
  have hInit := ready_invariant s a b output x y hA hB hOutput
  obtain ⟨ticks,final,he,hp,hCounter,hLimit,hOne,hInv,ht⟩ :=
    countedLoop_execution_at arrayProgram 42000 42001 42002 8 9 34 N 24
      (by decide) (by decide) guard_fetch (ProductInvariant s a b output x y)
      (by
        intro j current hj _ hc hl ho hCurrent
        exact body_execution s current N a b output j x y hCurrent hj hc hl ho
          hSeparateA hSeparateB hX hY)
      N 0 (ready s) (by omega)
      (by rw [ready,run_pc,hpc];rfl)
      (by simp [ready,run,setupAssignments,applyAssignment,destination,value])
      (by simpa [ready,run,setupAssignments,applyAssignment,destination,value] using hN)
      (by simp [ready,run,setupAssignments,applyAssignment,destination,value]) hInit
  have hTrace : execute arrayProgram (8+ticks) s = some final := by
    rw [execute_add,NLAComplexProductArrayProgram.setup_execute s hpc,Option.bind_some]
    exact he
  have hHalt : Halted arrayProgram final := by
    change arrayProgram[final.pc]? = some .halt
    rw [hp]
    exact NLAComplexProductArrayProgram.halt_fetch
  exact ⟨8+ticks,final,hTrace,hHalt,by omega,hp,hCounter,hInv.values,hInv.memory,hInv.indices,hInv.registers⟩

theorem arrayProgram_in_caller (before after : Program) (stop : Instruction)
    (N a b output : ℕ) (x y : ℕ → ℂ)
    (hSeparateA : a+2*N ≤ output ∨ output+2*N ≤ a)
    (hSeparateB : b+2*N ≤ output ∨ output+2*N ≤ b)
    (s : MachineState) (hpc : s.pc = before.length)
    (hN : s.indices 0 = N) (hA : s.indices 15 = a) (hB : s.indices 16 = b)
    (hOutput : s.indices 17 = output)
    (hX : ∀ i < N, readComplex s.memory a i = x i)
    (hY : ∀ i < N, readComplex s.memory b i = y i) :
    ∃ ticks final, execute (embedProgram before arrayProgram after stop) ticks s = some final ∧
      (embedProgram before arrayProgram after stop)[final.pc]? = some stop ∧
      ticks ≤ 26*N+9 ∧ final.pc = before.length+34 ∧ final.indices 42000 = N ∧
      (∀ i < N, readComplex final.memory output i = x i*y i) ∧
      (∀ z, z < output ∨ output+2*N ≤ z → final.memory z = s.memory z) ∧
      (∀ r, 42010 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 8 ≤ r → final.registers r = s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨ticks,result,he,hh,ht,hp,hCount,hValues,hm,hi,hr⟩ :=
    arrayProgram_correct N a b output x y hSeparateA hSeparateB initial rfl hN hA hB hOutput hX hY
  have hStart : relocateState before.length initial = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before arrayProgram after stop ticks initial result he
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before arrayProgram after stop result hh,ht,
    congrArg (before.length+·) hp,hCount,hValues,hm,hi,hr⟩

end NLAComplexProductArray
