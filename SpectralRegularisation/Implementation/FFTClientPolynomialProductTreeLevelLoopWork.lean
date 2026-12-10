module

/- Attributed source port of PolynomialProductTreeLevelLoopWork; original pinned source SHA256 deb3bb3bbca96abd7a8a6a3542b82a4f741bbdedcd4db260bef444c090c1d387. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeLevelCallsWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTreeLevelLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialProductTreeLevel
  NLAFFTClientPolynomialProductTreeLevelCalls

structure LevelInvariant (initial : MachineState) (P source output strideIn strideOut : ℕ)
    (children : ℕ → Polynomial ℂ) (j : ℕ) (s : MachineState) : Prop where
  capacity : s.indices 2081 = P
  sourceStride : s.indices 2084 = strideIn
  outputStride : s.indices 2085 = strideOut
  doubleStride : s.indices 2092 = 2*strideIn
  scratchOffset : s.indices 2093 = 4*P
  sourceCursor : s.indices 2090 = source+(2*j)*strideIn
  outputCursor : s.indices 2091 = output+j*strideOut
  coefficients : ∀ i < j, ∀ c < 2*P-1, readComplex s.memory (output+i*strideOut) c =
    (children (2*i)*children (2*i+1)).coeff c
  memory : ∀ x, x < output ∨ output+j*strideOut ≤ x → s.memory x = initial.memory x
  indices : ∀ r, 2100 ≤ r → s.indices r = initial.indices r
  registers : ∀ r, 32 ≤ r → s.registers r = initial.registers r

theorem source_row_end (P M source output strideIn i : ℕ) (hi : i < 2*M)
    (hStride : 2*P ≤ strideIn) (hBefore : source+2*M*strideIn ≤ output) :
    source+i*strideIn+2*P ≤ output := by
  have hMul := Nat.mul_le_mul_right strideIn (show i+1 ≤ 2*M by omega)
  rw [Nat.add_mul,Nat.one_mul] at hMul
  omega

theorem source_row_value (initial s : MachineState) (P M source output strideIn strideOut j i : ℕ)
    (children : ℕ → Polynomial ℂ) (hInv : LevelInvariant initial P source output strideIn strideOut children j s)
    (hi : i < 2*M) (hStride : 2*P ≤ strideIn) (hBefore : source+2*M*strideIn ≤ output)
    (hWords : ∀ i < 2*M, ∀ c < P, readComplex initial.memory (source+i*strideIn) c = (children i).coeff c) :
    ∀ c < P, readComplex s.memory (source+i*strideIn) c = (children i).coeff c := by
  have hEnd := source_row_end P M source output strideIn i hi hStride hBefore
  have hRead := NLAPolynomialProductTreeLeafLoop.readComplex_low_frame initial.memory s.memory
    (source+i*strideIn) P output (fun x hx => hInv.memory x (Or.inl hx)) hEnd
  intro c hc
  exact (hRead c hc).trans (hWords i hi c hc)

theorem previous_row_preserved (old new : ℕ → ℝ) (P output stride i j : ℕ)
    (hStride : 4*P ≤ stride) (hij : i < j)
    (hFrame : ∀ x, x < output+j*stride → new x = old x) :
    ∀ c < 2*P-1, readComplex new (output+i*stride) c = readComplex old (output+i*stride) c := by
  have hMul := Nat.mul_le_mul_right stride (show i+1 ≤ j by omega)
  apply NLAPolynomialProductTreeLeafLoop.readComplex_low_frame old new
    (output+i*stride) (2*P-1) (output+j*stride) hFrame
  rw [Nat.add_mul,Nat.one_mul] at hMul
  omega

theorem extended_memory (initial old new : ℕ → ℝ) (output stride extent j : ℕ)
    (hExtent : extent ≤ stride)
    (hOld : ∀ x, x < output ∨ output+j*stride ≤ x → old x = initial x)
    (hNew : ∀ x, x < output+j*stride ∨ output+j*stride+extent ≤ x → new x = old x) :
    ∀ x, x < output ∨ output+(j+1)*stride ≤ x → new x = initial x := by
  intro x hx
  have hNext : (j+1)*stride = j*stride+stride := by ring
  rw [hNext] at hx
  exact (hNew x (by rcases hx with h|h;exact Or.inl (by omega);exact Or.inr (by omega))).trans
    (hOld x (by rcases hx with h|h;exact Or.inl h;exact Or.inr (by omega)))

theorem body_execution (k P M source output strideIn strideOut j : ℕ) (hk : 32 ≤ k) (hP : 0 < P)
    (children : ℕ → Polynomial ℂ) (hDegree : ∀ i < 2*M, (children i).degree < (P : WithBot ℕ))
    (hInStride : 2*P ≤ strideIn) (hOutStride : (67*k+4)*P ≤ strideOut)
    (hBefore : source+2*M*strideIn ≤ output) (initial s : MachineState)
    (hWords : ∀ i < 2*M, ∀ c < P, readComplex initial.memory (source+i*strideIn) c = (children i).coeff c)
    (hInv : LevelInvariant initial P source output strideIn strideOut children j s)
    (hj : j < M) (hCounter : s.indices 2086 = j) (hLimit : s.indices 2087 = M) (hOne : s.indices 2088 = 1) :
    ∃ steps final, execute (levelProgram k) steps {s with pc := 11} = some final ∧
      steps ≤ NLAQuotientProductClientBackend.rootClock k P+10 ∧
      (levelProgram k)[final.pc]? = some (.indexAdd 2086 2086 2088 10) ∧
      final.indices 2086 = j ∧ final.indices 2087 = M ∧ final.indices 2088 = 1 ∧
      LevelInvariant initial P source output strideIn strideOut children (j+1)
        (countedLoopBump final 2086 2088 10) := by
  let arg := argumentState {s with pc := 11}
  have hArgs : execute (levelProgram k) 7 {s with pc := 11} = some arg := arguments_execute k _ rfl
  have hValues := arguments_values {s with pc := 11}
  have hArgPC : arg.pc = 18 := by
    change (NLANaturalIndexCode.run arguments {s with pc := 11}).pc = 18
    rw [NLANaturalIndexCode.run_pc]
    rfl
  have h0 : arg.indices 0 = P := hValues.1.trans hInv.capacity
  have h1 : arg.indices 1 = P := hValues.2.1.trans hInv.capacity
  have h15 : arg.indices 15 = source+(2*j)*strideIn := hValues.2.2.1.trans hInv.sourceCursor
  have h16 : arg.indices 16 = source+(2*j+1)*strideIn := by
    rw [hValues.2.2.2.1,hInv.sourceCursor,hInv.sourceStride]
    ring
  have h17 : arg.indices 17 = output+j*strideOut := hValues.2.2.2.2.1.trans hInv.outputCursor
  have h18 : arg.indices 18 = output+j*strideOut+4*P := by
    rw [hValues.2.2.2.2.2,hInv.outputCursor,hInv.scratchOffset]
  have hLeftIndex : 2*j < 2*M := by omega
  have hRightIndex : 2*j+1 < 2*M := by omega
  have hLeft := source_row_value initial s P M source output strideIn strideOut j (2*j) children
    hInv hLeftIndex hInStride hBefore hWords
  have hRight := source_row_value initial s P M source output strideIn strideOut j (2*j+1) children
    hInv hRightIndex hInStride hBefore hWords
  obtain ⟨t,product,heProduct,hpcProduct,htProduct,hw,hm,hi,hr⟩ :=
    product_execute k P (source+(2*j)*strideIn) (source+(2*j+1)*strideIn) (output+j*strideOut) hk hP
      (children (2*j)) (children (2*j+1)) (hDegree _ hLeftIndex) (hDegree _ hRightIndex)
      (Or.inl (by have h := source_row_end P M source output strideIn (2*j) hLeftIndex hInStride hBefore;omega))
      (Or.inl (by have h := source_row_end P M source output strideIn (2*j+1) hRightIndex hInStride hBefore;omega))
      arg hArgPC h0 h1 h15 h16 h17 h18
      (by simpa only [arg,argumentState_memory] using hLeft)
      (by simpa only [arg,argumentState_memory] using hRight)
  rw [argumentState_memory] at hm
  let final := advanced k product
  have hAdvance : execute (levelProgram k) 2 product = some final := advance_execute k product hpcProduct
  have hGlobal (r : ℕ) (hr : 2080 ≤ r) : product.indices r = s.indices r :=
    (hi r (by omega)).trans (argumentState_indices {s with pc := 11} r hr)
  have hSame (r : ℕ) (hr : 2080 ≤ r) (hp : r ≠ 2090) (ho : r ≠ 2091) :
      final.indices r = s.indices r := (advanced_indices k product r hp ho).trans (hGlobal r hr)
  have hBump (r : ℕ) (hr : r ≠ 2086) :
      (countedLoopBump final 2086 2088 10).indices r = final.indices r := by
    simp [countedLoopBump,Function.update_of_ne hr]
  have hSource : final.indices 2090 = source+(2*(j+1))*strideIn := by
    simp only [final,advanced,Function.update_apply]
    norm_num
    rw [hGlobal 2090 (by decide),hGlobal 2092 (by decide),hInv.sourceCursor,hInv.doubleStride]
    ring
  have hOutput : final.indices 2091 = output+(j+1)*strideOut := by
    simp only [final,advanced,Function.update_apply]
    norm_num
    rw [hGlobal 2091 (by decide),hGlobal 2085 (by decide),hInv.outputCursor,hInv.outputStride]
    ring
  have hExtent : 4*P+NLAQuotientProductClientBackend.scratchWords k P ≤ strideOut := by
    rw [scratch_extent]
    exact hOutStride
  have hFour : 4*P ≤ strideOut := by omega
  have hTrace : execute (levelProgram k) (7+t+2) {s with pc := 11} = some final := by
    rw [execute_add,execute_add,hArgs,Option.bind_some,heProduct,Option.bind_some,hAdvance]
  refine ⟨7+t+2,final,hTrace,by omega,increment_fetch k,
    (hSame 2086 (by decide) (by decide) (by decide)).trans hCounter,
    (hSame 2087 (by decide) (by decide) (by decide)).trans hLimit,
    (hSame 2088 (by decide) (by decide) (by decide)).trans hOne,?_⟩
  refine {
    capacity := (hBump 2081 (by decide)).trans ((hSame 2081 (by decide) (by decide) (by decide)).trans hInv.capacity)
    sourceStride := (hBump 2084 (by decide)).trans ((hSame 2084 (by decide) (by decide) (by decide)).trans hInv.sourceStride)
    outputStride := (hBump 2085 (by decide)).trans ((hSame 2085 (by decide) (by decide) (by decide)).trans hInv.outputStride)
    doubleStride := (hBump 2092 (by decide)).trans ((hSame 2092 (by decide) (by decide) (by decide)).trans hInv.doubleStride)
    scratchOffset := (hBump 2093 (by decide)).trans ((hSame 2093 (by decide) (by decide) (by decide)).trans hInv.scratchOffset)
    sourceCursor := (hBump 2090 (by decide)).trans hSource
    outputCursor := (hBump 2091 (by decide)).trans hOutput
    coefficients := ?_
    memory := ?_
    indices := ?_
    registers := ?_ }
  · intro i hi c hc
    change readComplex product.memory (output+i*strideOut) c = _
    by_cases hOld : i < j
    · exact (previous_row_preserved s.memory product.memory P output strideOut i j hFour hOld
        (fun x hx => hm x (Or.inl hx)) c hc).trans (hInv.coefficients i hOld c hc)
    · have hij : i = j := by omega
      subst i
      exact hw c hc
  · change ∀ x, x < output ∨ output+(j+1)*strideOut ≤ x → product.memory x = initial.memory x
    apply extended_memory initial.memory s.memory product.memory output strideOut
      (4*P+NLAQuotientProductClientBackend.scratchWords k P) j hExtent hInv.memory
    intro x hx
    apply hm x
    simpa only [Nat.add_assoc] using hx
  · intro r hr
    exact (hBump r (by omega)).trans ((hSame r (by omega) (by omega) (by omega)).trans (hInv.indices r hr))
  · intro r hreg
    change product.registers r = initial.registers r
    exact (hr r hreg).trans ((congrFun (argumentState_registers {s with pc := 11}) r).trans (hInv.registers r hreg))

end NLAFFTClientPolynomialProductTreeLevelLoop
