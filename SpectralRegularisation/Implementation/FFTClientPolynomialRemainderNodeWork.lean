module

/- Attributed source port of PolynomialRemainderNodeWork; original pinned source SHA256 598a2b51fe49830f729b27a7a622f43f7323325cd692c50bfdee6e0dac619ff0. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialRemainderNodeCallsWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialRemainderNode
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAFFTClientPolynomialRemainderNodeProgram NLAFFTClientPolynomialRemainderNodeCalls Polynomial

theorem remainder_support (p g : Polynomial ℂ) (N C : ℕ) (hg : g.Monic)
    (hp : p.degree < (N : WithBot ℕ)) (hBound : g.degree ≤ (C : WithBot ℕ)) :
    (p %ₘ g).degree < ((min N C : ℕ) : WithBot ℕ) := by
  have hN : (p %ₘ g).degree < (N : WithBot ℕ) := degree_modByMonic_le_left.trans_lt hp
  have hC : (p %ₘ g).degree < (C : WithBot ℕ) := (degree_modByMonic_lt p hg).trans_le hBound
  by_cases h : N ≤ C
  · simpa only [min_eq_left h] using hN
  · simpa only [min_eq_right (by omega : C ≤ N)] using hC

theorem nodeProgram_correct (k N Uq psrc qsrc W C output : ℕ) (hk : 32 ≤ k)
    (hPBefore : psrc+2*N ≤ W) (hQBefore : qsrc+2*Uq ≤ W) (hOutputBefore : output+2*C ≤ W)
    (p g : Polynomial ℂ) (hg : g.Monic) (hp : p.degree < (N : WithBot ℕ)) (hq : g.degree < (Uq : WithBot ℕ))
    (hBound : g.degree ≤ (C : WithBot ℕ)) (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 2300 = N) (hUq : s.indices 2301 = Uq) (hPBase : s.indices 2302 = psrc)
    (hQBase : s.indices 2303 = qsrc) (hW : s.indices 2304 = W) (hC : s.indices 2305 = C)
    (hOutput : s.indices 2306 = output)
    (hPWords : ∀ i < N, readComplex s.memory psrc i = p.coeff i)
    (hQWords : ∀ i < Uq, readComplex s.memory qsrc i = g.coeff i) :
    ∃ steps final, execute (nodeProgram k) steps s = some final ∧ Halted (nodeProgram k) final ∧
      final.pc = address k 5 ∧ steps ≤ divisionClock k N Uq g.natDegree+19*C+49 ∧
      final.indices 0 = C ∧ final.indices 17 = output ∧
      (∀ i < C, readComplex final.memory output i = (p %ₘ g).coeff i) ∧
      (∀ x, (x < output ∨ output+2*C ≤ x) → (x < W ∨ workspaceEnd k N W g.natDegree ≤ x) →
        final.memory x = s.memory x) ∧
      (∀ r, 2360 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  let args := prepared k 0 1 inputAssignments s
  have heArgs : execute (nodeProgram k) 7 s = some args :=
    setup_execution k 0 1 inputAssignments (by decide) rfl s (by simpa [address,blockLengths] using hpc)
  obtain ⟨hArgN,hArgUq,hArgP,hArgQ,hArgW⟩ := input_values {s with pc := 0}
  have hArgsMemory : args.memory = s.memory := setup_memory k 0 1 inputAssignments s
  obtain ⟨td,division,heDivision,hpcDivision,hDegree,hRem,hDivMemory,hDivIndices,hDivRegisters,htDiv⟩ :=
    division_execution k N Uq psrc qsrc W hk hPBefore hQBefore p g hg hp hq args rfl
      (hArgN.trans hN) (hArgUq.trans hUq) (hArgP.trans hPBase) (hArgQ.trans hQBase) (hArgW.trans hW)
      (by simpa only [hArgsMemory] using hPWords) (by simpa only [hArgsMemory] using hQWords)
  have hDivHigh (r : ℕ) (hr : 2300 ≤ r) : division.indices r = s.indices r :=
    (hDivIndices r (by omega)).trans (setup_index k 0 1 r inputAssignments s
      (by simp [inputAssignments,destination];omega))
  let copyArgs := prepared k 2 3 copyAssignments division
  have heCopyArgs : execute (nodeProgram k) 10 division = some copyArgs :=
    setup_execution k 2 3 copyAssignments (by decide) rfl division hpcDivision
  obtain ⟨hCopyC,hCopySource,hCopyOutput,hCopyZero⟩ := copy_values {division with pc := 0}
  have hCopyCapacity : copyArgs.indices 0 = C := hCopyC.trans ((hDivHigh 2305 (by decide)).trans hC)
  have hCopySource' : copyArgs.indices 16 = W+2*(g.natDegree+1) := by
    change copyArgs.indices 16 = division.indices 2304+2*(division.indices 1043+1) at hCopySource
    rw [hCopySource,hDivHigh 2304 (by decide),hW,hDegree]
  have hCopyOutput' : copyArgs.indices 17 = output := hCopyOutput.trans ((hDivHigh 2306 (by decide)).trans hOutput)
  have hCopyN : copyArgs.indices 2300 = N :=
    (setup_index k 2 3 2300 copyAssignments division (by simp [copyAssignments,destination])).trans
      ((hDivHigh 2300 (by decide)).trans hN)
  have hCopyC' : copyArgs.indices 2305 = C :=
    (setup_index k 2 3 2305 copyAssignments division (by simp [copyAssignments,destination])).trans
      ((hDivHigh 2305 (by decide)).trans hC)
  obtain ⟨minimum,heMinimum,hpcMinimum,hMin,hMinMemory,hMinRegisters,hMinIndices⟩ :=
    minimum_execution k copyArgs rfl hCopyZero
  have hMinPrefix : minimum.indices 1 = min N C := by rw [hMin,hCopyN,hCopyC']
  have hMinimumMemory : minimum.memory = division.memory := hMinMemory.trans (setup_memory k 2 3 copyAssignments division)
  have hPrefixWords : ∀ i < min N C, readComplex minimum.memory (W+2*(g.natDegree+1)) i = (p %ₘ g).coeff i := by
    intro i hi
    rw [hMinimumMemory]
    exact hRem i (lt_of_lt_of_le hi (min_le_left N C))
  obtain ⟨tp,final,hePad,hpcFinal,hRows,hCount,hDestination,hPadMemory,hPadIndices,hPadRegisters,htPad⟩ :=
    pad_execution k C (min N C) (W+2*(g.natDegree+1)) output (p %ₘ g) (min_le_right N C)
      (remainder_support p g N C hg hp hBound) (by omega) minimum hpcMinimum
      ((hMinIndices 0 (by decide)).trans hCopyCapacity) hMinPrefix
      ((hMinIndices 16 (by decide)).trans hCopySource') ((hMinIndices 17 (by decide)).trans hCopyOutput') hPrefixWords
  have hTrace : execute (nodeProgram k) (7+td+10+3+tp) s = some final := by
    rw [execute_add,execute_add,execute_add,execute_add,heArgs,Option.bind_some,heDivision,
      Option.bind_some,heCopyArgs,Option.bind_some,heMinimum,Option.bind_some,hePad]
  refine ⟨7+td+10+3+tp,final,hTrace,node_halted k final hpcFinal,hpcFinal,by omega,hCount,hDestination,hRows,?_,?_,?_⟩
  · intro x hOut hWork
    exact (hPadMemory x hOut).trans
      ((congrFun hMinimumMemory x).trans ((hDivMemory x hWork).trans (congrFun hArgsMemory x)))
  · intro r hr
    exact (hPadIndices r (by omega)).trans
      ((hMinIndices r (by omega)).trans
        ((setup_index k 2 3 r copyAssignments division (by simp [copyAssignments,destination];omega)).trans
          ((hDivIndices r (by omega)).trans
            (setup_index k 0 1 r inputAssignments s (by simp [inputAssignments,destination];omega)))))
  · intro r hr
    exact (hPadRegisters r (by omega)).trans
      ((congrFun hMinRegisters r).trans
        ((congrFun (setup_registers k 2 3 copyAssignments division) r).trans
          ((hDivRegisters r hr).trans (congrFun (setup_registers k 0 1 inputAssignments s) r))))

theorem nodeProgram_in_caller (before after : Program) (stop : Instruction)
    (k N Uq psrc qsrc W C output : ℕ) (hk : 32 ≤ k)
    (hPBefore : psrc+2*N ≤ W) (hQBefore : qsrc+2*Uq ≤ W) (hOutputBefore : output+2*C ≤ W)
    (p g : Polynomial ℂ) (hg : g.Monic) (hp : p.degree < (N : WithBot ℕ)) (hq : g.degree < (Uq : WithBot ℕ))
    (hBound : g.degree ≤ (C : WithBot ℕ)) (s : MachineState) (hpc : s.pc = before.length)
    (hN : s.indices 2300 = N) (hUq : s.indices 2301 = Uq) (hPBase : s.indices 2302 = psrc)
    (hQBase : s.indices 2303 = qsrc) (hW : s.indices 2304 = W) (hC : s.indices 2305 = C)
    (hOutput : s.indices 2306 = output)
    (hPWords : ∀ i < N, readComplex s.memory psrc i = p.coeff i)
    (hQWords : ∀ i < Uq, readComplex s.memory qsrc i = g.coeff i) :
    ∃ steps final, execute (embedProgram before (nodeProgram k) after stop) steps s = some final ∧
      (embedProgram before (nodeProgram k) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+address k 5 ∧ steps ≤ divisionClock k N Uq g.natDegree+19*C+49 ∧
      final.indices 0 = C ∧ final.indices 17 = output ∧
      (∀ i < C, readComplex final.memory output i = (p %ₘ g).coeff i) ∧
      (∀ x, (x < output ∨ output+2*C ≤ x) → (x < W ∨ workspaceEnd k N W g.natDegree ≤ x) →
        final.memory x = s.memory x) ∧
      (∀ r, 2360 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t,result,he,hh,hpFinal,ht,hCount,hDestination,hRows,hm,hi,hr⟩ :=
    nodeProgram_correct k N Uq psrc qsrc W C output hk hPBefore hQBefore hOutputBefore p g hg hp hq hBound
      initial rfl hN hUq hPBase hQBase hW hC hOutput hPWords hQWords
  have hStart : relocateState before.length initial = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before (nodeProgram k) after stop t initial result he
  rw [hStart] at hTrace
  exact ⟨t,relocateState before.length result,hTrace,
    embedProgram_halt_target before (nodeProgram k) after stop result hh,
    by change before.length+result.pc = _;rw [hpFinal],ht,hCount,hDestination,hRows,hm,hi,hr⟩

end NLAFFTClientPolynomialRemainderNode
