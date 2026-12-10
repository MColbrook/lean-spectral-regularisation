module

/- Attributed source port of PolynomialRemainderLevelLoopWork; original pinned source SHA256 3383b25699a46803b46af46036fc2916e0437a856455cfa97d5816ca798057c3. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialRemainderLevelProgramWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeLevelLoopWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialRemainderLevelLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAFFTClientPolynomialRemainderLevelProgram NLAPolynomialProductTreeAlgebra NLAPolynomialRemainderTreeAlgebra
  NLAFFTClientPolynomialRemainderPairTree

structure LevelInvariant (initial : MachineState) (k m h psrc qsrc output stride W : ℕ)
    (p : Polynomial ℂ) (points : ℕ → ℂ) (j : ℕ) (s : MachineState) : Prop where
  capacity : s.indices 2453 = 2^h
  workspace : s.indices 2457 = W
  divisorStride : s.indices 2458 = stride
  parentStep : s.indices 2459 = 4*(2^h)
  divisorStep : s.indices 2460 = 2*stride
  parentCursor : s.indices 2454 = psrc+j*(4*(2^h))
  divisorCursor : s.indices 2455 = qsrc+(2*j)*stride
  outputCursor : s.indices 2456 = output+j*(4*(2^h))
  coefficients : ∀ i < 2*j, ∀ c < 2^h,
    readComplex s.memory (output+i*(2*(2^h))) c = (nodeRemainder p m points h i).coeff c
  memory : ∀ x, (x < output ∨ output+j*(4*(2^h)) ≤ x) →
    (x < W ∨ NLAFFTClientPolynomialRemainderPairCalls.workspaceEnd k (2^h) W ≤ x) → s.memory x = initial.memory x
  indices : ∀ r, 2480 ≤ r → s.indices r = initial.indices r
  registers : ∀ r, 32 ≤ r → s.registers r = initial.registers r

theorem parent_row_end (M j R psrc output : ℕ) (hj : j < M) (hBefore : psrc+M*(4*R) ≤ output) :
    psrc+j*(4*R)+4*R ≤ output := by
  have hMul := Nat.mul_le_mul_right (4*R) (show j+1 ≤ M by omega)
  rw [Nat.add_mul,Nat.one_mul] at hMul
  omega

theorem previous_child_preserved (old new : ℕ → ℝ) (R output i j : ℕ) (hij : i < 2*j)
    (hLow : ∀ x, x < output+j*(4*R) → new x = old x) :
    ∀ c < R, readComplex new (output+i*(2*R)) c = readComplex old (output+i*(2*R)) c := by
  apply NLAPolynomialProductTreeLeafLoop.readComplex_low_frame old new (output+i*(2*R)) R (output+j*(4*R)) hLow
  have hMul := Nat.mul_le_mul_right (2*R) (show i+1 ≤ 2*j by omega)
  nlinarith only [hMul]

theorem body_execution (initial s : MachineState) (k m h M psrc qsrc output stride W j : ℕ)
    (hk : 32 ≤ k) (p : Polynomial ℂ) (points : ℕ → ℂ)
    (hStride : 2*(2^h+1) ≤ stride) (hPBefore : psrc+M*(4*(2^h)) ≤ output)
    (hQBefore : qsrc+2*M*stride ≤ output) (hOutputBefore : output+M*(4*(2^h)) ≤ W)
    (hPWords : ∀ i < M, ∀ c < 2*(2^h), readComplex initial.memory (psrc+i*(4*(2^h))) c =
      (nodeRemainder p m points (h+1) i).coeff c)
    (hQWords : ∀ i < 2*M, ∀ c < 2^h+1, readComplex initial.memory (qsrc+i*stride) c =
      (nodePolynomial m points h i).coeff c)
    (hInv : LevelInvariant initial k m h psrc qsrc output stride W p points j s)
    (hj : j < M) (hCounter : s.indices 2450 = j) (hLimit : s.indices 2451 = M) (hOne : s.indices 2452 = 1) :
    ∃ steps final, execute (levelProgram k) steps {s with pc := 15} = some final ∧
      steps ≤ pairClock k (2^h)+11 ∧
      (levelProgram k)[final.pc]? = some (.indexAdd 2450 2450 2452 14) ∧
      final.indices 2450 = j ∧ final.indices 2451 = M ∧ final.indices 2452 = 1 ∧
      LevelInvariant initial k m h psrc qsrc output stride W p points (j+1) (countedLoopBump final 2450 2452 14) := by
  let R := 2^h
  change 2*(R+1) ≤ stride at hStride
  change psrc+M*(4*R) ≤ output at hPBefore
  change output+M*(4*R) ≤ W at hOutputBefore
  let arg := argumentState {s with pc := 15}
  have heArgs : execute (levelProgram k) 7 {s with pc := 15} = some arg := arguments_execute k _ rfl
  have hArgV := arguments_values {s with pc := 15}
  have hArgPC : arg.pc = 22 := by
    change (run arguments {s with pc := 15}).pc = 22
    rw [run_pc]
    rfl
  have hArgR : arg.indices 2400 = R := hArgV.1.trans hInv.capacity
  have hArgP : arg.indices 2401 = psrc+j*(4*R) := hArgV.2.1.trans hInv.parentCursor
  have hArgQ : arg.indices 2402 = qsrc+(2*j)*stride := hArgV.2.2.1.trans hInv.divisorCursor
  have hArgOut : arg.indices 2403 = output+j*(4*R) := hArgV.2.2.2.1.trans hInv.outputCursor
  have hArgW : arg.indices 2404 = W := hArgV.2.2.2.2.1.trans hInv.workspace
  have hArgStride : arg.indices 2405 = stride := hArgV.2.2.2.2.2.trans hInv.divisorStride
  have hOutputW : output ≤ W := by omega
  have hLow : ∀ x, x < output → s.memory x = initial.memory x :=
    fun x hx => hInv.memory x (Or.inl hx) (Or.inl (by omega))
  have hParentEnd := parent_row_end M j R psrc output hj hPBefore
  have hQLeftIndex : 2*j < 2*M := by omega
  have hQRightIndex : 2*j+1 < 2*M := by omega
  have hQLeftEnd := NLAFFTClientPolynomialProductTreeLevelLoop.source_row_end (R+1) M qsrc output stride (2*j)
    hQLeftIndex hStride hQBefore
  have hQRightEnd := NLAFFTClientPolynomialProductTreeLevelLoop.source_row_end (R+1) M qsrc output stride (2*j+1)
    hQRightIndex hStride hQBefore
  have hParent : ∀ c < 2*R, readComplex arg.memory (psrc+j*(4*R)) c = (nodeRemainder p m points (h+1) j).coeff c := by
    intro c hc
    rw [arguments_memory]
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame initial.memory s.memory
      (psrc+j*(4*R)) (2*R) output hLow (by omega) c hc).trans (hPWords j hj c hc)
  have hLeft : ∀ c < R+1, readComplex arg.memory (qsrc+(2*j)*stride) c = (nodePolynomial m points h (2*j)).coeff c := by
    intro c hc
    rw [arguments_memory]
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame initial.memory s.memory
      (qsrc+(2*j)*stride) (R+1) output hLow hQLeftEnd c hc).trans (hQWords (2*j) hQLeftIndex c hc)
  have hRight : ∀ c < R+1, readComplex arg.memory (qsrc+(2*j)*stride+stride) c = (nodePolynomial m points h (2*j+1)).coeff c := by
    have hBase : qsrc+(2*j)*stride+stride = qsrc+(2*j+1)*stride := by ring
    rw [hBase]
    intro c hc
    rw [arguments_memory]
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame initial.memory s.memory
      (qsrc+(2*j+1)*stride) (R+1) output hLow hQRightEnd c hc).trans (hQWords (2*j+1) hQRightIndex c hc)
  have hOutEnd : output+j*(4*R)+4*R ≤ W := by
    have hMul := Nat.mul_le_mul_right (4*R) (show j+1 ≤ M by omega)
    rw [Nat.add_mul,Nat.one_mul] at hMul
    omega
  obtain ⟨t,result,hePair,hhPair,hpcPair,htPair,hRowsLeft,hRowsRight,hMemory,hIndices,hRegisters⟩ :=
    tree_pair_correct k m h j (psrc+j*(4*R)) (qsrc+(2*j)*stride) stride (output+j*(4*R)) W hk
      (by omega) (by
        have hBase : qsrc+(2*j)*stride+stride = qsrc+(2*j+1)*stride := by ring
        rw [hBase]
        omega)
      hOutEnd p points {arg with pc := 0} rfl hArgR hArgP hArgQ hArgOut hArgW hArgStride hParent hLeft hRight
  let returned := NLAPolynomialProductTreeLeafArray.nextState 22
    ((NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+22) result
  have heReturn : execute (levelProgram k) (t+1) arg = some returned := by
    have he := NLAPolynomialProductTreeLeafArray.embedded_continue (beforePair k)
      (NLAFFTClientPolynomialRemainderPairProgram.pairProgram k) (tail k)
      ((NLAFFTClientPolynomialRemainderPairProgram.pairProgram k).length+22) arg result
      (hArgPC.trans (beforePair_length k).symm) t hePair hhPair
    simpa only [levelProgram,beforePair_length,returned] using he
  change ∀ x, (x < output+j*(4*R) ∨ output+j*(4*R)+4*R ≤ x) →
    (x < W ∨ NLAFFTClientPolynomialRemainderPairCalls.workspaceEnd k R W ≤ x) → result.memory x = arg.memory x at hMemory
  rw [arguments_memory] at hMemory
  have hGlobal (r : ℕ) (hr : 2450 ≤ r) : returned.indices r = s.indices r :=
    (hIndices r (by omega)).trans (arguments_indices {s with pc := 15} r hr)
  let final := advanced k returned
  have heAdvance : execute (levelProgram k) 3 returned = some final := advance_execute k returned rfl
  have hSame (r : ℕ) (hr : 2450 ≤ r) (hp : r ≠ 2454) (hq : r ≠ 2455) (ho : r ≠ 2456) :
      final.indices r = s.indices r := (advanced_indices k returned r hp hq ho).trans (hGlobal r hr)
  have hParentCursor : final.indices 2454 = psrc+(j+1)*(4*R) := by
    simp only [final,advanced,Function.update_apply]
    norm_num
    rw [hGlobal 2454 (by decide),hGlobal 2459 (by decide),hInv.parentCursor,hInv.parentStep]
    ring
  have hDivisorCursor : final.indices 2455 = qsrc+(2*(j+1))*stride := by
    simp only [final,advanced,Function.update_apply]
    norm_num
    rw [hGlobal 2455 (by decide),hGlobal 2460 (by decide),hInv.divisorCursor,hInv.divisorStep]
    ring
  have hOutputCursor : final.indices 2456 = output+(j+1)*(4*R) := by
    simp only [final,advanced,Function.update_apply]
    norm_num
    rw [hGlobal 2456 (by decide),hGlobal 2459 (by decide),hInv.outputCursor,hInv.parentStep]
    ring
  have hBump (r : ℕ) (hr : r ≠ 2450) : (countedLoopBump final 2450 2452 14).indices r = final.indices r := by
    simp [countedLoopBump,Function.update_of_ne hr]
  have hTrace : execute (levelProgram k) (7+(t+1)+3) {s with pc := 15} = some final := by
    rw [execute_add,execute_add,heArgs,Option.bind_some,heReturn,Option.bind_some,heAdvance]
  refine ⟨7+(t+1)+3,final,hTrace,by omega,increment_fetch k,
    (hSame 2450 (by decide) (by decide) (by decide) (by decide)).trans hCounter,
    (hSame 2451 (by decide) (by decide) (by decide) (by decide)).trans hLimit,
    (hSame 2452 (by decide) (by decide) (by decide) (by decide)).trans hOne,?_⟩
  refine {
    capacity := (hBump 2453 (by decide)).trans ((hSame 2453 (by decide) (by decide) (by decide) (by decide)).trans hInv.capacity)
    workspace := (hBump 2457 (by decide)).trans ((hSame 2457 (by decide) (by decide) (by decide) (by decide)).trans hInv.workspace)
    divisorStride := (hBump 2458 (by decide)).trans ((hSame 2458 (by decide) (by decide) (by decide) (by decide)).trans hInv.divisorStride)
    parentStep := (hBump 2459 (by decide)).trans ((hSame 2459 (by decide) (by decide) (by decide) (by decide)).trans hInv.parentStep)
    divisorStep := (hBump 2460 (by decide)).trans ((hSame 2460 (by decide) (by decide) (by decide) (by decide)).trans hInv.divisorStep)
    parentCursor := (hBump 2454 (by decide)).trans hParentCursor
    divisorCursor := (hBump 2455 (by decide)).trans hDivisorCursor
    outputCursor := (hBump 2456 (by decide)).trans hOutputCursor
    coefficients := ?_
    memory := ?_
    indices := ?_
    registers := ?_ }
  · intro i hi c hc
    change readComplex result.memory (output+i*(2*R)) c = _
    by_cases hOld : i < 2*j
    · exact (previous_child_preserved s.memory result.memory R output i j hOld
        (fun x hx => hMemory x (Or.inl hx) (Or.inl (by omega))) c hc).trans (hInv.coefficients i hOld c hc)
    · have hCases : i = 2*j ∨ i = 2*j+1 := by omega
      rcases hCases with rfl|rfl
      · have hBase : output+(2*j)*(2*R) = output+j*(4*R) := by ring
        simpa only [hBase] using hRowsLeft c hc
      · have hBase : output+(2*j+1)*(2*R) = output+j*(4*R)+2*R := by ring
        simpa only [hBase] using hRowsRight c hc
  · intro x hx hWork
    change result.memory x = initial.memory x
    change x < output ∨ output+(j+1)*(4*R) ≤ x at hx
    have hEnd : output+j*(4*R)+4*R = output+(j+1)*(4*R) := by ring
    exact (hMemory x (by rw [hEnd];omega) hWork).trans
      (hInv.memory x (by change x < output ∨ output+j*(4*R) ≤ x;omega) hWork)
  · intro r hr
    exact (hBump r (by omega)).trans
      ((hSame r (by omega) (by omega) (by omega) (by omega)).trans (hInv.indices r hr))
  · intro r hr
    change result.registers r = initial.registers r
    exact (hRegisters r hr).trans ((congrFun (arguments_registers {s with pc := 15}) r).trans (hInv.registers r hr))

end NLAFFTClientPolynomialRemainderLevelLoop
