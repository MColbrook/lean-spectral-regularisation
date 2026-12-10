module

/- Attributed source port of PolynomialRemainderPairWork; original pinned source SHA256 9aff9aa43e7e2b3d102fb21b79f0589b887de6269be6026e025c46638f249b12. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialRemainderPairCallsWork
public import SpectralRegularisation.Implementation.PolynomialProductTreeLeafLoopWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialRemainderPair
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAFFTClientPolynomialRemainderPairProgram NLAFFTClientPolynomialRemainderPairCalls

theorem pairProgram_correct (k R psrc qsrc stride output W : ℕ) (hk : 32 ≤ k)
    (hPBefore : psrc+4*R ≤ output) (hQBefore : qsrc+stride+2*(R+1) ≤ output) (hOutputBefore : output+4*R ≤ W)
    (p left right : Polynomial ℂ) (hLeft : left.Monic) (hRight : right.Monic)
    (hp : p.degree < ((2*R : ℕ) : WithBot ℕ)) (hLeftDegree : left.degree ≤ (R : WithBot ℕ))
    (hRightDegree : right.degree ≤ (R : WithBot ℕ)) (s : MachineState) (hpc : s.pc = 0)
    (hR : s.indices 2400 = R) (hPBase : s.indices 2401 = psrc) (hQBase : s.indices 2402 = qsrc)
    (hOutput : s.indices 2403 = output) (hW : s.indices 2404 = W) (hStride : s.indices 2405 = stride)
    (hPWords : ∀ i < 2*R, readComplex s.memory psrc i = p.coeff i)
    (hLeftWords : ∀ i < R+1, readComplex s.memory qsrc i = left.coeff i)
    (hRightWords : ∀ i < R+1, readComplex s.memory (qsrc+stride) i = right.coeff i) :
    ∃ steps final, execute (pairProgram k) steps s = some final ∧ Halted (pairProgram k) final ∧
      final.pc = address k 4 ∧
      steps ≤ NLAFFTClientPolynomialRemainderNodeCalls.divisionClock k (2*R) (R+1) left.natDegree+
        NLAFFTClientPolynomialRemainderNodeCalls.divisionClock k (2*R) (R+1) right.natDegree+38*R+121 ∧
      (∀ i < R, readComplex final.memory output i = (p %ₘ left).coeff i) ∧
      (∀ i < R, readComplex final.memory (output+2*R) i = (p %ₘ right).coeff i) ∧
      (∀ x, (x < output ∨ output+4*R ≤ x) → (x < W ∨ workspaceEnd k R W ≤ x) → final.memory x = s.memory x) ∧
      (∀ r, 2420 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  let firstArgs := prepared k 0 1 firstAssignments s
  have heArgs : execute (pairProgram k) 12 s = some firstArgs :=
    setup_execution k 0 1 firstAssignments (by decide) rfl s (by simpa [address,blockLengths] using hpc)
  obtain ⟨hFirstN,hFirstUq,hFirstP,hFirstQ,hFirstW,hFirstR,hFirstOut,hFirstOne,hFirstDouble⟩ :=
    first_values {s with pc := 0}
  change firstArgs.indices 2300 = 2*s.indices 2400 at hFirstN
  change firstArgs.indices 2301 = s.indices 2400+1 at hFirstUq
  change firstArgs.indices 2412 = 2*s.indices 2400 at hFirstDouble
  rw [hR] at hFirstN hFirstUq hFirstDouble
  have hFirstMemory : firstArgs.memory = s.memory := setup_memory k 0 1 firstAssignments s
  have hFirstInputN : firstArgs.indices 2300 = 2*R := hFirstN
  have hFirstInputUq : firstArgs.indices 2301 = R+1 := hFirstUq
  obtain ⟨tl,first,heLeft,hpcFirst,hRowsLeft,hMemoryLeft,hIndicesLeft,hRegistersLeft,htLeft⟩ :=
    node_execution k 1 2 R psrc qsrc W output hk (by decide) rfl (by omega) (by omega) (by omega)
      p left hLeft hp hLeftDegree firstArgs rfl hFirstInputN hFirstInputUq
      (hFirstP.trans hPBase) (hFirstQ.trans hQBase) (hFirstW.trans hW) (hFirstR.trans hR) (hFirstOut.trans hOutput)
      (by simpa only [hFirstMemory] using hPWords) (by simpa only [hFirstMemory] using hLeftWords)
  rw [hFirstMemory] at hMemoryLeft
  have hFirstGlobal (r : ℕ) (hr : 2400 ≤ r) (h10 : r ≠ 2410) (h11 : r ≠ 2411) (h12 : r ≠ 2412) :
      first.indices r = s.indices r := (hIndicesLeft r (by omega)).trans
    (setup_index k 0 1 r firstAssignments s (by simp [firstAssignments,destination];omega))
  have hOne : first.indices 2411 = 1 := (hIndicesLeft 2411 (by decide)).trans hFirstOne
  have hDouble : first.indices 2412 = 2*R := by
    exact (hIndicesLeft 2412 (by decide)).trans hFirstDouble
  let secondArgs := prepared k 2 3 secondAssignments first
  have heSecondArgs : execute (pairProgram k) 9 first = some secondArgs :=
    setup_execution k 2 3 secondAssignments (by decide) rfl first hpcFirst
  obtain ⟨hSecondN,hSecondUq,hSecondP,hSecondQ,hSecondW,hSecondR,hSecondOut⟩ := second_values {first with pc := 0}
  change secondArgs.indices 2301 = first.indices 2400+first.indices 2411 at hSecondUq
  change secondArgs.indices 2303 = first.indices 2402+first.indices 2405 at hSecondQ
  change secondArgs.indices 2306 = first.indices 2403+first.indices 2412 at hSecondOut
  have hSecondInputUq : secondArgs.indices 2301 = R+1 := by
    rw [hSecondUq,hFirstGlobal 2400 (by decide) (by decide) (by decide) (by decide),hR,hOne]
  have hSecondInputQ : secondArgs.indices 2303 = qsrc+stride := by
    rw [hSecondQ,hFirstGlobal 2402 (by decide) (by decide) (by decide) (by decide),
      hFirstGlobal 2405 (by decide) (by decide) (by decide) (by decide),hQBase,hStride]
  have hSecondInputOut : secondArgs.indices 2306 = output+2*R := by
    rw [hSecondOut,hFirstGlobal 2403 (by decide) (by decide) (by decide) (by decide),hOutput,hDouble]
  have hSecondMemory : secondArgs.memory = first.memory := setup_memory k 2 3 secondAssignments first
  have hLow : ∀ x, x < output → first.memory x = s.memory x := by
    intro x hx
    exact hMemoryLeft x (Or.inl hx) (Or.inl (by omega))
  have hPWordsSecond : ∀ i < 2*R, readComplex secondArgs.memory psrc i = p.coeff i := by
    intro i hi
    rw [hSecondMemory]
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory first.memory psrc (2*R) output hLow
      (by omega) i hi).trans (hPWords i hi)
  have hQWordsSecond : ∀ i < R+1, readComplex secondArgs.memory (qsrc+stride) i = right.coeff i := by
    intro i hi
    rw [hSecondMemory]
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory first.memory (qsrc+stride) (R+1)
      output hLow hQBefore i hi).trans (hRightWords i hi)
  obtain ⟨tr,final,heRight,hpcFinal,hRowsRight,hMemoryRight,hIndicesRight,hRegistersRight,htRight⟩ :=
    node_execution k 3 4 R psrc (qsrc+stride) W (output+2*R) hk (by decide) rfl (by omega) (by omega) (by omega)
      p right hRight hp hRightDegree secondArgs rfl (hSecondN.trans hDouble) hSecondInputUq
      (hSecondP.trans ((hFirstGlobal 2401 (by decide) (by decide) (by decide) (by decide)).trans hPBase))
      hSecondInputQ (hSecondW.trans ((hFirstGlobal 2404 (by decide) (by decide) (by decide) (by decide)).trans hW))
      (hSecondR.trans ((hFirstGlobal 2400 (by decide) (by decide) (by decide) (by decide)).trans hR))
      hSecondInputOut hPWordsSecond hQWordsSecond
  rw [hSecondMemory] at hMemoryRight
  have hTrace : execute (pairProgram k) (12+tl+9+tr) s = some final := by
    rw [execute_add,execute_add,execute_add,heArgs,Option.bind_some,heLeft,Option.bind_some,
      heSecondArgs,Option.bind_some,heRight]
  refine ⟨12+tl+9+tr,final,hTrace,pair_halted k final hpcFinal,hpcFinal,by omega,?_,hRowsRight,?_,?_,?_⟩
  · intro i hi
    have hBeforeSecond : ∀ x, x < output+2*R → final.memory x = first.memory x := by
      intro x hx
      exact hMemoryRight x (Or.inl hx) (Or.inl (by omega))
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame first.memory final.memory output R (output+2*R)
      hBeforeSecond le_rfl i hi).trans (hRowsLeft i hi)
  · intro x hOut hWork
    exact (hMemoryRight x (by omega) hWork).trans (hMemoryLeft x (by omega) hWork)
  · intro r hr
    exact (hIndicesRight r (by omega)).trans
      ((setup_index k 2 3 r secondAssignments first (by simp [secondAssignments,destination];omega)).trans
        (hFirstGlobal r (by omega) (by omega) (by omega) (by omega)))
  · intro r hr
    exact (hRegistersRight r hr).trans
      ((congrFun (setup_registers k 2 3 secondAssignments first) r).trans
        ((hRegistersLeft r hr).trans (congrFun (setup_registers k 0 1 firstAssignments s) r)))

end NLAFFTClientPolynomialRemainderPair
