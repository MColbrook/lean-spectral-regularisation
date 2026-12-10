module

public import SpectralRegularisation.Implementation.NaturalCeilLogWork
public import SpectralRegularisation.Implementation.NewtonReciprocalInitialisationWork
public import SpectralRegularisation.Implementation.NewtonReciprocalLoopWork

@[expose] public section

/-! Ordinary-input reciprocal front end: actual capacity discovery,
actual scalar/table initialization and actual precision-doubling iteration.
Only the explicit multiplication-program contract remains conditional. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLATruncatedReciprocalMachine

open DeterministicSpectralRegularisation NLAPolynomialDegree NLANewtonReciprocal
  NLANewtonDivisionAlgebra NLANaturalCeilLog NLANewtonStepMachine
  NLANewtonReciprocalInitialisation NLANewtonReciprocalLoop

def workCapacity (M N : ℕ) : ℕ := 2^(Nat.clog 2 (max M N))

def inputCode : Program := [
  .indexLiteral 2 0 1,
  .indexBranchLT 1041 1042 2 3,
  .indexAdd 105 1042 2 4,
  .indexAdd 105 1041 2 4]

def capacityBridge : Program := [.indexAdd 1024 103 2 13, .indexAdd 1036 100 2 14]

def beforeInitialise : Program := inputCode ++
  ceilLogProgram.map (relocateInstruction 4 (.indexLiteral 2 0 12)) ++ capacityBridge

def beforeLoop : Program := beforeInitialise ++
  initialiseProgram.map (relocateInstruction 14 (.indexLiteral 2 0 151))

def reciprocalProgram (code : Program) : Program :=
  embedProgram beforeLoop (reciprocalLoopProgram code) [] .halt

def afterCapacity (code : Program) : Program := capacityBridge ++
  initialiseProgram.map (relocateInstruction 14 (.indexLiteral 2 0 151)) ++
  (reciprocalLoopProgram code).map (relocateInstruction 151 .halt)

def afterInitialise (code : Program) : Program :=
  (reciprocalLoopProgram code).map (relocateInstruction 151 .halt)

theorem inputCode_length : inputCode.length = 4 := by decide
theorem beforeInitialise_length : beforeInitialise.length = 14 := by decide
theorem beforeLoop_length : beforeLoop.length = 151 := by decide

theorem reciprocalProgram_length (code : Program) :
    (reciprocalProgram code).length = 289+2*code.length := by
  simp [reciprocalProgram, embedProgram, beforeLoop_length, reciprocalLoopProgram_length]
  omega

theorem program_as_capacity (code : Program) : reciprocalProgram code =
    embedProgram inputCode ceilLogProgram (afterCapacity code) (.indexLiteral 2 0 12) := by
  simp only [reciprocalProgram, embedProgram, beforeLoop_length, inputCode_length]
  simp [beforeLoop, beforeInitialise, afterCapacity, List.append_assoc]

theorem program_as_initialise (code : Program) : reciprocalProgram code =
    embedProgram beforeInitialise initialiseProgram (afterInitialise code) (.indexLiteral 2 0 151) := by
  simp only [reciprocalProgram, embedProgram, beforeLoop_length, beforeInitialise_length]
  simp [beforeLoop, afterInitialise, List.append_assoc]

def inputState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  {s with pc := 4, indices := Function.update ix 105 (max (s.indices 1041) (s.indices 1042))}

theorem input_execute (code : Program) (s : MachineState) (hpc : s.pc = 0) :
    execute (reciprocalProgram code) 3 s = some (inputState s) := by
  rw [program_as_capacity code]
  by_cases h : s.indices 1041 < s.indices 1042
  · simp [execute, step, embedProgram, inputCode, inputState, hpc, h, Nat.max_eq_right h.le]
  · have h' : s.indices 1042 ≤ s.indices 1041 := by omega
    simp [execute, step, embedProgram, inputCode, inputState, hpc, h, Nat.max_eq_left h']

def initialiseReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 1024 (s.indices 103)
  {s with pc := 14, indices := Function.update ix 1036 (s.indices 100)}

theorem capacity_bridge_execute (code : Program) (s : MachineState)
    (hStop : (reciprocalProgram code)[s.pc]? = some (.indexLiteral 2 0 12)) :
    execute (reciprocalProgram code) 3 s = some (initialiseReady s) := by
  have h0 := after_instruction inputCode ceilLogProgram (afterCapacity code) (.indexLiteral 2 0 12) 0
  have h1 := after_instruction inputCode ceilLogProgram (afterCapacity code) (.indexLiteral 2 0 12) 1
  rw [← program_as_capacity code] at h0 h1
  simp only [inputCode_length, ceilLogProgram_length] at h0 h1
  simp only [afterCapacity, capacityBridge, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1
  norm_num at h0 h1
  simp [execute, step, hStop, h0, h1, initialiseReady]

def loopReady (s : MachineState) : MachineState :=
  {s with pc := 151, indices := Function.update s.indices 2 0}

theorem loop_bridge_execute (code : Program) (s : MachineState)
    (hStop : (reciprocalProgram code)[s.pc]? = some (.indexLiteral 2 0 151)) :
    execute (reciprocalProgram code) 1 s = some (loopReady s) := by
  simp [execute, step, hStop, loopReady]

theorem prefix_inverse_is_canonical (P N : ℕ) (hNP : N ≤ P)
    (f : Polynomial ℂ) (hf0 : f.coeff 0 ≠ 0) (g : Polynomial ℂ)
    (hg : ReciprocalPrecision P f g) : truncate N g = inverseAt f N := by
  have hp := precision_weaken N P f g hNP hg
  have hi := inverseAt_precision f N hf0
  have h := reciprocal_action N f g 1 (inverseAt f N) hp hi
  simpa only [one_mul, truncate_eq_self N _ (inverseAt_degree f N)] using h

/-- Capacity, scalar inverse and every padded coefficient table are
computed by this program. Only the explicit actual-product contract remains
conditional; neither an inverse table nor a dyadic-capacity witness is input. -/
theorem reciprocalProgram_correct (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock) (M N source wb : ℕ)
    (hSep : source+2*M ≤ wb ∨ wb+10*workCapacity M N+scratchWords (workCapacity M N) ≤ source)
    (f : Polynomial ℂ) (hf : f.degree < (M : WithBot ℕ)) (hf0 : f.coeff 0 ≠ 0)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hM : initial.indices 1041 = M) (hN : initial.indices 1042 = N)
    (hS : initial.indices 1040 = source) (hW : initial.indices 1026 = wb)
    (hWords : ∀ i < M, readComplex initial.memory source i = f.coeff i) :
    ∃ steps final, execute (reciprocalProgram code) steps initial = some final ∧
      Halted (reciprocalProgram code) final ∧ final.pc = 288+2*code.length ∧
      final.indices 1036 = Nat.clog 2 (max M N) ∧
      final.indices 1024 = workCapacity M N ∧ final.indices 1025 = workCapacity M N ∧
      final.indices 1026 = wb ∧ M ≤ workCapacity M N ∧ N ≤ workCapacity M N ∧
      0 < workCapacity M N ∧ workCapacity M N < 2*max 1 (max M N) ∧
      (∀ i < workCapacity M N, readComplex final.memory wb i = f.coeff i) ∧
      (∀ i < workCapacity M N, readComplex final.memory (wb+2*workCapacity M N) i =
        (inverseApprox f (Nat.clog 2 (max M N))).coeff i) ∧
      (∀ i < N, readComplex final.memory (wb+2*workCapacity M N) i = (inverseAt f N).coeff i) ∧
      (∀ addr, addr < wb ∨ wb+10*workCapacity M N+scratchWords (workCapacity M N) ≤ addr →
        final.memory addr = initial.memory addr) ∧
      (∀ i, 1037 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ Nat.clog 2 (max M N)*(2*clock (workCapacity M N)+48*workCapacity M N+102)+
        38*workCapacity M N+3*Nat.clog 2 (max M N)+125 := by
  let K := Nat.clog 2 (max M N)
  let P := workCapacity M N
  have hInput := input_execute code initial hpc
  obtain ⟨sc, exc, stopc, pcc, hKc, hPc, hBound, hPos, hUpper, hLeast, hQc, hMc, hRc, hIc⟩ :=
    ceilLogProgram_in_caller inputCode (afterCapacity code) (.indexLiteral 2 0 12)
      (max M N) (inputState initial) (by simp [inputState, inputCode_length])
      (by simp [inputState, hM, hN])
  rw [← program_as_capacity code] at exc stopc
  have hCapValue : sc.indices 103 = P := by simpa [P, workCapacity, hKc] using hPc
  have hMLe : M ≤ P := (le_max_left M N).trans (by simpa [hCapValue] using hBound)
  have hNLe : N ≤ P := (le_max_right M N).trans (by simpa [hCapValue] using hBound)
  have hPpos : 0 < P := by simpa [hCapValue] using hPos
  have hPupper : P < 2*max 1 (max M N) := by simpa [hCapValue] using hUpper
  have hBridge := capacity_bridge_execute code sc stopc
  have hInitP : (initialiseReady sc).indices 1024 = P := by simp [initialiseReady, hCapValue]
  have hSaved (i : ℕ) (hi100 : i ≠ 100) (hi102 : i ≠ 102) (hi103 : i ≠ 103) (hi104 : i ≠ 104) :=
    hIc i hi100 hi102 hi103 hi104
  have hInitW : (initialiseReady sc).indices 1026 = wb := by
    simpa [initialiseReady, inputState, hW] using hSaved 1026 (by decide) (by decide) (by decide) (by decide)
  have hInitM : (initialiseReady sc).indices 1041 = M := by
    simpa [initialiseReady, inputState, hM] using hSaved 1041 (by decide) (by decide) (by decide) (by decide)
  have hInitS : (initialiseReady sc).indices 1040 = source := by
    simpa [initialiseReady, inputState, hS] using hSaved 1040 (by decide) (by decide) (by decide) (by decide)
  have hInitK : (initialiseReady sc).indices 1036 = K := by simpa [initialiseReady, K] using hKc
  have hInitWords : ∀ i < M, readComplex (initialiseReady sc).memory source i = f.coeff i := by
    simpa only [initialiseReady, hMc, inputState] using hWords
  have hInitSep : source+2*M ≤ wb ∨ wb+6*P ≤ source := by
    rcases hSep with h | h
    · exact Or.inl h
    · right; change wb+10*P+scratchWords P ≤ source at h; omega
  obtain ⟨ti, si, exi, stopi, pci, hPi, hNi, hWi, hFi, hGi, hMi, hIi, hRi, costi⟩ :=
    initialiseProgram_in_caller beforeInitialise (afterInitialise code) (.indexLiteral 2 0 151)
      P M source wb hPpos hMLe hInitSep f hf hf0 (initialiseReady sc)
      (by simp [initialiseReady, beforeInitialise_length]) hInitP hInitW hInitM hInitS hInitWords
  rw [← program_as_initialise code] at exi stopi
  have hLoopBridge := loop_bridge_execute code si stopi
  have hfP : f.degree < ((2^K : ℕ) : WithBot ℕ) :=
    hf.trans_le (by exact_mod_cast hMLe)
  obtain ⟨tl, final, exl, stopl, pcl, hPl, hNl, hWl, hFl, hGl, hMl, hIl, hRl, costl⟩ :=
    reciprocalLoopProgram_in_caller beforeLoop [] .halt code scratchWords clock backend K wb f hfP
      (loopReady si) (by simp [loopReady, beforeLoop_length]) hPi hWi hFi hGi
  change execute (reciprocalProgram code) tl (loopReady si) = some final at exl
  change (reciprocalProgram code)[final.pc]? = some .halt at stopl
  have hFinalK : final.indices 1036 = K :=
    (hIl 1036 (by decide)).trans ((hIi 1036 (by decide)).trans hInitK)
  have e0 := NLAScalarTrialSelector.execute_trans _ 3 (3*K+5) initial (inputState initial) sc hInput exc
  have e1 := NLAScalarTrialSelector.execute_trans _ (3+(3*K+5)) 3 initial sc (initialiseReady sc) e0 hBridge
  have e2 := NLAScalarTrialSelector.execute_trans _ (3+(3*K+5)+3) ti initial _ si e1 exi
  have e3 := NLAScalarTrialSelector.execute_trans _ (3+(3*K+5)+3+ti) 1 initial si (loopReady si) e2 hLoopBridge
  have e4 := NLAScalarTrialSelector.execute_trans _ (3+(3*K+5)+3+ti+1) tl initial _ final e3 exl
  have hCanonical : truncate N (inverseApprox f K) = inverseAt f N :=
    prefix_inverse_is_canonical P N hNLe f hf0 _ (inverseApprox_precision f hf0 K)
  refine ⟨3+(3*K+5)+3+ti+1+tl, final, e4, stopl, ?_, hFinalK, hPl, hNl, hWl,
    hMLe, hNLe, hPpos, hPupper, hFl, hGl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [beforeLoop_length] at pcl
    omega
  · intro i hi
    exact (hGl i (lt_of_lt_of_le hi hNLe)).trans
      ((truncate_coeff_below N (inverseApprox f K) i hi).symm.trans
        (congrArg (fun p : Polynomial ℂ => p.coeff i) hCanonical))
  · intro addr hAddr
    change addr < wb ∨ wb+10*P+scratchWords P ≤ addr at hAddr
    have hl : addr < wb+2*P ∨ wb+10*P+scratchWords P ≤ addr := by
      rcases hAddr with h | h <;> omega
    have hi : addr < wb ∨ wb+6*P ≤ addr := by
      rcases hAddr with h | h <;> omega
    exact (hMl addr hl).trans ((hMi addr hi).trans (congrFun hMc addr))
  · intro i hi
    have hA : i ≠ 2 := by omega
    have hB : i ≠ 1024 := by omega
    have hC : i ≠ 1036 := by omega
    have hD : i ≠ 105 := by omega
    calc
      final.indices i = (loopReady si).indices i := hIl i (by omega)
      _ = si.indices i := by simp [loopReady, Function.update_of_ne hA]
      _ = (initialiseReady sc).indices i := hIi i (by omega)
      _ = sc.indices i := by
        simp [initialiseReady, Function.update_of_ne hA, Function.update_of_ne hB, Function.update_of_ne hC]
      _ = (inputState initial).indices i := hSaved i (by omega) (by omega) (by omega) (by omega)
      _ = initial.indices i := by simp [inputState, Function.update_of_ne hA, Function.update_of_ne hD]
  · intro i hi
    exact (hRl i hi).trans ((hRi i hi).trans (congrFun hRc i))
  · change tl ≤ K*(2*clock P+48*P+102)+2 at costl
    change 3+(3*K+5)+3+ti+1+tl ≤ K*(2*clock P+48*P+102)+38*P+3*K+125
    omega

theorem reciprocalProgram_in_caller (before after : Program) (stop : Instruction)
    (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock) (M N source wb : ℕ)
    (hSep : source+2*M ≤ wb ∨ wb+10*workCapacity M N+scratchWords (workCapacity M N) ≤ source)
    (f : Polynomial ℂ) (hf : f.degree < (M : WithBot ℕ)) (hf0 : f.coeff 0 ≠ 0)
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hM : initial.indices 1041 = M) (hN : initial.indices 1042 = N)
    (hS : initial.indices 1040 = source) (hW : initial.indices 1026 = wb)
    (hWords : ∀ i < M, readComplex initial.memory source i = f.coeff i) :
    ∃ steps final, execute (embedProgram before (reciprocalProgram code) after stop) steps initial = some final ∧
      (embedProgram before (reciprocalProgram code) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+(288+2*code.length) ∧
      final.indices 1036 = Nat.clog 2 (max M N) ∧
      final.indices 1024 = workCapacity M N ∧ final.indices 1025 = workCapacity M N ∧
      final.indices 1026 = wb ∧ M ≤ workCapacity M N ∧ N ≤ workCapacity M N ∧
      0 < workCapacity M N ∧ workCapacity M N < 2*max 1 (max M N) ∧
      (∀ i < workCapacity M N, readComplex final.memory wb i = f.coeff i) ∧
      (∀ i < workCapacity M N, readComplex final.memory (wb+2*workCapacity M N) i =
        (inverseApprox f (Nat.clog 2 (max M N))).coeff i) ∧
      (∀ i < N, readComplex final.memory (wb+2*workCapacity M N) i = (inverseAt f N).coeff i) ∧
      (∀ addr, addr < wb ∨ wb+10*workCapacity M N+scratchWords (workCapacity M N) ≤ addr →
        final.memory addr = initial.memory addr) ∧
      (∀ i, 1037 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ Nat.clog 2 (max M N)*(2*clock (workCapacity M N)+48*workCapacity M N+102)+
        38*workCapacity M N+3*Nat.clog 2 (max M N)+125 := by
  obtain ⟨t, final, hRun, hHalt, hPc, hK, hP, hNf, hWf, hMP, hNP, hPos, hUpper,
      hFf, hGf, hReq, hMem, hIx, hReal, hCost⟩ :=
    reciprocalProgram_correct code scratchWords clock backend M N source wb hSep f hf hf0
      {initial with pc := 0} rfl hM hN hS hW hWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before (reciprocalProgram code) after stop t
    {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨t, relocateState before.length final, hAll,
    embedProgram_halt_target before (reciprocalProgram code) after stop final hHalt,
    congrArg (before.length+·) hPc, hK, hP, hNf, hWf, hMP, hNP, hPos, hUpper,
    hFf, hGf, hReq, hMem, hIx, hReal, hCost⟩

end NLATruncatedReciprocalMachine

end
