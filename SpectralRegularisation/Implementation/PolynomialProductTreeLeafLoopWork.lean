module

/- Invariants for the actual counted leaf-array loop. Every body trace will
   be instantiated by the concrete argument, leaf and pointer instructions. -/
public import SpectralRegularisation.Implementation.PolynomialProductTreeLeafArrayWork

@[expose] public section

noncomputable section
namespace NLAPolynomialProductTreeLeafLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAPolynomialProductTreeLeaf NLAPolynomialProductTreeLeafArray

structure LeafInvariant (initial : MachineState) (m source output stride : ℕ)
    (points : ℕ → ℂ) (j : ℕ) (s : MachineState) : Prop where
  count : s.indices 2048 = m
  point : s.indices 2056 = source+2*j
  destination : s.indices 2057 = output+j*stride
  rowStride : s.indices 2055 = stride
  two : s.indices 2058 = 2
  coefficients : ∀ i < j, ∀ c < 2, readComplex s.memory (output+i*stride) c =
    (leafPolynomial (decide (i < m)) (points i)).coeff c
  memory : ∀ x, x < output ∨ output+j*stride ≤ x → s.memory x = initial.memory x
  indices : ∀ r, 2060 ≤ r → s.indices r = initial.indices r
  registers : ∀ r, 4 ≤ r → s.registers r = initial.registers r

theorem argumentState_memory (s : MachineState) : (argumentState s).memory = s.memory := by
  dsimp only [argumentState,nextState,relocateState]
  exact run_memory arguments {s with pc := 0}

theorem argumentState_registers (s : MachineState) : (argumentState s).registers = s.registers := by
  dsimp only [argumentState,nextState,relocateState]
  exact run_reals arguments {s with pc := 0}

theorem argumentState_indices (s : MachineState) :
    ∀ r, 2048 ≤ r → (argumentState s).indices r = s.indices r := by
  intro r hr
  dsimp only [argumentState,nextState,relocateState]
  apply run_index_outside
  simp [arguments,destination]
  omega

theorem advanced_indices (s : MachineState) (r : ℕ) (hPoint : r ≠ 2056) (hDestination : r ≠ 2057) :
    (advanced s).indices r = s.indices r := by
  simp [advanced,Function.update_of_ne hPoint,Function.update_of_ne hDestination]

theorem readComplex_low_frame (old new : ℕ → ℝ) (base count stop : ℕ)
    (hLow : ∀ x, x < stop → new x = old x) (hEnd : base+2*count ≤ stop) :
    ∀ i < count, readComplex new base i = readComplex old base i := by
  intro i hi
  apply Complex.ext
  · exact hLow _ (by omega)
  · exact hLow _ (by omega)

theorem previous_row_preserved (old new : ℕ → ℝ) (output stride i j : ℕ) (hStride : 4 ≤ stride)
    (hij : i < j) (hFrame : ∀ x, x < output+j*stride ∨ output+j*stride+4 ≤ x → new x = old x) :
    ∀ c < 2, readComplex new (output+i*stride) c = readComplex old (output+i*stride) c := by
  have hMul := Nat.mul_le_mul_right stride (show i+1 ≤ j by omega)
  apply readComplex_low_frame old new (output+i*stride) 2 (output+j*stride)
  · intro x hx;exact hFrame x (Or.inl hx)
  · nlinarith only [hMul,hStride]

theorem argument_input_word (initial s : MachineState) (m source output stride j : ℕ)
    (points : ℕ → ℂ) (hInv : LeafInvariant initial m source output stride points j s)
    (_hCounter : s.indices 2052 = j) (hBefore : source+2*m ≤ output)
    (hWords : ∀ i < m, readComplex initial.memory source i = points i) (hj : j < m) :
    inputWord (argumentState s) = points j := by
  have hValues := arguments_values s
  have hSource : (argumentState s).indices 15 = source+2*j := hValues.2.2.1.trans hInv.point
  have hRead : inputWord (argumentState s) = readComplex s.memory source j := by
    simp only [inputWord,hSource,argumentState_memory,readComplex]
  rw [hRead]
  have hLow : ∀ x, x < output → s.memory x = initial.memory x :=
    fun x hx => hInv.memory x (Or.inl hx)
  rw [readComplex_low_frame initial.memory s.memory source m output hLow hBefore j hj]
  exact hWords j hj

theorem new_row_value (initial s final : MachineState) (m source output stride j : ℕ)
    (points : ℕ → ℂ) (hInv : LeafInvariant initial m source output stride points j s)
    (hCounter : s.indices 2052 = j) (hBefore : source+2*m ≤ output)
    (hWords : ∀ i < m, readComplex initial.memory source i = points i)
    (hLeaf : ∀ c < 2, readComplex final.memory ((argumentState s).indices 16) c =
      (leafPolynomial (decide ((argumentState s).indices 0 < (argumentState s).indices 1))
        (inputWord (argumentState s))).coeff c) :
    ∀ c < 2, readComplex final.memory (output+j*stride) c =
      (leafPolynomial (decide (j < m)) (points j)).coeff c := by
  have hValues := arguments_values s
  have h0 : (argumentState s).indices 0 = j := hValues.1.trans hCounter
  have h1 : (argumentState s).indices 1 = m := hValues.2.1.trans hInv.count
  have h16 : (argumentState s).indices 16 = output+j*stride := hValues.2.2.2.trans hInv.destination
  rw [h16,h0,h1] at hLeaf
  by_cases hj : j < m
  · rw [argument_input_word initial s m source output stride j points hInv hCounter hBefore hWords hj] at hLeaf
    exact hLeaf
  · simpa only [decide_eq_false hj,leafPolynomial,Bool.false_eq_true,ite_false] using hLeaf

theorem extended_memory (initial old new : ℕ → ℝ) (output stride j : ℕ) (hStride : 4 ≤ stride)
    (hOld : ∀ x, x < output ∨ output+j*stride ≤ x → old x = initial x)
    (hNew : ∀ x, x < output+j*stride ∨ output+j*stride+4 ≤ x → new x = old x) :
    ∀ x, x < output ∨ output+(j+1)*stride ≤ x → new x = initial x := by
  intro x hx
  have hNext : (j+1)*stride = j*stride+stride := by ring
  rw [hNext] at hx
  exact (hNew x (by rcases hx with h|h; exact Or.inl (by omega);exact Or.inr (by omega))).trans
    (hOld x (by rcases hx with h|h;exact Or.inl h;exact Or.inr (by omega)))

theorem body_execution (initial s : MachineState) (m L source output stride j : ℕ)
    (points : ℕ → ℂ) (hStride : 4 ≤ stride) (hBefore : source+2*m ≤ output)
    (hWords : ∀ i < m, readComplex initial.memory source i = points i)
    (hInv : LeafInvariant initial m source output stride points j s)
    (hCounter : s.indices 2052 = j) (hLimit : s.indices 2053 = L) (hOne : s.indices 2054 = 1) :
    ∃ steps final, execute leafArrayProgram steps {s with pc := 8} = some final ∧ steps ≤ 25 ∧
      leafArrayProgram[final.pc]? = some (.indexAdd 2052 2052 2054 7) ∧
      final.indices 2052 = j ∧ final.indices 2053 = L ∧ final.indices 2054 = 1 ∧
      LeafInvariant initial m source output stride points (j+1) (countedLoopBump final 2052 2054 7) := by
  have hArgs : execute leafArrayProgram 6 {s with pc := 8} = some (argumentState s) :=
    arguments_execute {s with pc := 8} rfl
  obtain ⟨t,leaf,heLeaf,hpcLeaf,htLeaf,hCoefficients,hMemory,hIndices,hRegisters⟩ :=
    leaf_execute (argumentState s) rfl
  have hValues := arguments_values s
  have hDestination : (argumentState s).indices 16 = output+j*stride :=
    hValues.2.2.2.trans hInv.destination
  rw [hDestination,argumentState_memory] at hMemory
  have hRow := new_row_value initial s leaf m source output stride j points hInv hCounter hBefore hWords hCoefficients
  have hGlobal (r : ℕ) (hr : 2048 ≤ r) : leaf.indices r = s.indices r :=
    (hIndices r (by omega) (by omega)).trans (argumentState_indices s r hr)
  let final := advanced leaf
  have hAdvance : execute leafArrayProgram 2 leaf = some final := advance_execute leaf hpcLeaf
  have hSame (r : ℕ) (hr : 2048 ≤ r) (hp : r ≠ 2056) (hd : r ≠ 2057) :
      final.indices r = s.indices r := (advanced_indices leaf r hp hd).trans (hGlobal r hr)
  have hPoint : final.indices 2056 = source+2*(j+1) := by
    simp only [final,advanced,Function.update_apply]
    norm_num
    rw [hGlobal 2056 (by decide),hGlobal 2058 (by decide),hInv.point,hInv.two]
    omega
  have hDestinationFinal : final.indices 2057 = output+(j+1)*stride := by
    simp only [final,advanced,Function.update_apply]
    norm_num
    rw [hGlobal 2057 (by decide),hGlobal 2055 (by decide),hInv.destination,hInv.rowStride]
    ring
  have hBump (r : ℕ) (hr : r ≠ 2052) :
      (countedLoopBump final 2052 2054 7).indices r = final.indices r := by
    simp [countedLoopBump,Function.update_of_ne hr]
  have hTrace : execute leafArrayProgram (6+t+2) {s with pc := 8} = some final := by
    rw [execute_add,execute_add,hArgs,Option.bind_some,heLeaf,Option.bind_some,hAdvance]
  refine ⟨6+t+2,final,hTrace,by omega,increment_fetch,
    (hSame 2052 (by decide) (by decide) (by decide)).trans hCounter,
    (hSame 2053 (by decide) (by decide) (by decide)).trans hLimit,
    (hSame 2054 (by decide) (by decide) (by decide)).trans hOne,?_⟩
  refine {
    count := ?_
    point := ?_
    destination := ?_
    rowStride := ?_
    two := ?_
    coefficients := ?_
    memory := ?_
    indices := ?_
    registers := ?_ }
  · exact (hBump 2048 (by decide)).trans ((hSame 2048 (by decide) (by decide) (by decide)).trans hInv.count)
  · exact (hBump 2056 (by decide)).trans hPoint
  · exact (hBump 2057 (by decide)).trans hDestinationFinal
  · exact (hBump 2055 (by decide)).trans ((hSame 2055 (by decide) (by decide) (by decide)).trans hInv.rowStride)
  · exact (hBump 2058 (by decide)).trans ((hSame 2058 (by decide) (by decide) (by decide)).trans hInv.two)
  · intro i hi c hc
    change readComplex leaf.memory (output+i*stride) c = _
    by_cases hOld : i < j
    · exact (previous_row_preserved s.memory leaf.memory output stride i j hStride hOld hMemory c hc).trans
        (hInv.coefficients i hOld c hc)
    · have hij : i = j := by omega
      subst i
      exact hRow c hc
  · change ∀ x, x < output ∨ output+(j+1)*stride ≤ x → leaf.memory x = initial.memory x
    exact extended_memory initial.memory s.memory leaf.memory output stride j hStride hInv.memory hMemory
  · intro r hr
    exact (hBump r (by omega)).trans
      ((hSame r (by omega) (by omega) (by omega)).trans (hInv.indices r hr))
  · intro r hr
    change leaf.registers r = initial.registers r
    exact (hRegisters r hr).trans ((congrFun (argumentState_registers s) r).trans (hInv.registers r hr))

theorem ready_invariant (s : MachineState) (m source output stride : ℕ) (points : ℕ → ℂ)
    (hM : s.indices 2048 = m) (hSource : s.indices 2050 = source)
    (hOutput : s.indices 2051 = output) (hStride : s.indices 2055 = stride) :
    LeafInvariant s m source output stride points 0 (ready s) := by
  refine {
    count := by simpa [ready] using hM
    point := by simp [ready,hSource]
    destination := by simp [ready,hOutput]
    rowStride := by simpa [ready] using hStride
    two := by simp [ready]
    coefficients := by intro i hi;omega
    memory := by intro x hx;rfl
    indices := ?_
    registers := by intro r hr;rfl }
  intro r hr
  simp [ready,Function.update_of_ne (by omega : r ≠ 7),
    Function.update_of_ne (by omega : r ≠ 2052),Function.update_of_ne (by omega : r ≠ 2053),
    Function.update_of_ne (by omega : r ≠ 2054),Function.update_of_ne (by omega : r ≠ 2058),
    Function.update_of_ne (by omega : r ≠ 2056),Function.update_of_ne (by omega : r ≠ 2057)]

/-- The fixed program actually fills every requested leaf row, using original
    points for i<m and the polynomial1 for padding. All setup/control is charged. -/
theorem leafArrayProgram_correct (m L source output stride : ℕ) (points : ℕ → ℂ)
    (hStride : 4 ≤ stride) (hBefore : source+2*m ≤ output) (s : MachineState)
    (hpc : s.pc = 0) (hM : s.indices 2048 = m) (hL : s.indices 2049 = L)
    (hSource : s.indices 2050 = source) (hOutput : s.indices 2051 = output)
    (hStrideIndex : s.indices 2055 = stride)
    (hWords : ∀ i < m, readComplex s.memory source i = points i) :
    ∃ steps final, execute leafArrayProgram steps s = some final ∧ Halted leafArrayProgram final ∧
      final.pc = 41 ∧ steps ≤ 27*L+8 ∧ final.indices 2052 = L ∧
      final.indices 2056 = source+2*L ∧ final.indices 2057 = output+L*stride ∧
      (∀ i < L, ∀ c < 2, readComplex final.memory (output+i*stride) c =
        (leafPolynomial (decide (i < m)) (points i)).coeff c) ∧
      (∀ x, x < output ∨ output+L*stride ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 2060 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 4 ≤ r → final.registers r = s.registers r) := by
  have hInit := ready_invariant s m source output stride points hM hSource hOutput hStrideIndex
  obtain ⟨t,final,he,hpcFinal,hCounter,hLimit,hOne,hInv,ht⟩ :=
    countedLoop_execution_at leafArrayProgram 2052 2053 2054 7 8 41 L 25
      (by decide) (by decide) guard_fetch (LeafInvariant s m source output stride points)
      (by
        intro j current _ _ hc hl ho hCurrent
        exact body_execution s current m L source output stride j points hStride hBefore hWords hCurrent hc hl ho)
      L 0 (ready s) (by omega) rfl (by simp [ready]) (by simp [ready,hL]) (by simp [ready]) hInit
  have hTrace : execute leafArrayProgram (7+t) s = some final := by
    rw [execute_add,NLAPolynomialProductTreeLeafArray.setup_execute s hpc,Option.bind_some,he]
  have hHalt : Halted leafArrayProgram final := by
    change leafArrayProgram[final.pc]? = some .halt
    rw [hpcFinal]
    exact halt_fetch
  exact ⟨7+t,final,hTrace,hHalt,hpcFinal,by omega,hCounter,hInv.point,hInv.destination,
    hInv.coefficients,hInv.memory,hInv.indices,hInv.registers⟩

theorem leafArrayProgram_in_caller (before after : Program) (stop : Instruction)
    (m L source output stride : ℕ) (points : ℕ → ℂ)
    (hStride : 4 ≤ stride) (hBefore : source+2*m ≤ output) (s : MachineState)
    (hpc : s.pc = before.length) (hM : s.indices 2048 = m) (hL : s.indices 2049 = L)
    (hSource : s.indices 2050 = source) (hOutput : s.indices 2051 = output)
    (hStrideIndex : s.indices 2055 = stride)
    (hWords : ∀ i < m, readComplex s.memory source i = points i) :
    ∃ steps final, execute (embedProgram before leafArrayProgram after stop) steps s = some final ∧
      (embedProgram before leafArrayProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+41 ∧ steps ≤ 27*L+8 ∧ final.indices 2052 = L ∧
      final.indices 2056 = source+2*L ∧ final.indices 2057 = output+L*stride ∧
      (∀ i < L, ∀ c < 2, readComplex final.memory (output+i*stride) c =
        (leafPolynomial (decide (i < m)) (points i)).coeff c) ∧
      (∀ x, x < output ∨ output+L*stride ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 2060 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 4 ≤ r → final.registers r = s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t,result,he,hh,hp,ht,hCounter,hPoint,hDestination,hw,hm,hi,hr⟩ :=
    leafArrayProgram_correct m L source output stride points hStride hBefore initial rfl
      hM hL hSource hOutput hStrideIndex hWords
  have hStart : relocateState before.length initial = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before leafArrayProgram after stop t initial result he
  rw [hStart] at hTrace
  exact ⟨t,relocateState before.length result,hTrace,
    embedProgram_halt_target before leafArrayProgram after stop result hh,
    by change before.length+result.pc = _;rw [hp],ht,hCounter,hPoint,hDestination,hw,hm,hi,hr⟩

end NLAPolynomialProductTreeLeafLoop
