module

/- Attributed source port of PolynomialProductTreeLevelProgramWork; original pinned source SHA256 82dd9eaf9d05fb40fcd2a7e945a0703b3b95ea4f39f294895f012f0c63d38cfe. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeLevelLoopWork
public import SpectralRegularisation.Implementation.PolynomialProductTreeAlgebraWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialProductTreeLevelProgram
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialProductTreeLevel
  NLAFFTClientPolynomialProductTreeLevelLoop NLANaturalIndexCode

theorem ready_invariant (s : MachineState) (P source output strideIn strideOut : ℕ)
    (children : ℕ → Polynomial ℂ) (hP : s.indices 2081 = P) (hSource : s.indices 2082 = source)
    (hOutput : s.indices 2083 = output) (hIn : s.indices 2084 = strideIn) (hOut : s.indices 2085 = strideOut) :
    LevelInvariant s P source output strideIn strideOut children 0 (ready s) := by
  refine {
    capacity := ?_
    sourceStride := ?_
    outputStride := ?_
    doubleStride := ?_
    scratchOffset := ?_
    sourceCursor := ?_
    outputCursor := ?_
    coefficients := by intro i hi;omega
    memory := by intro x hx;exact congrFun (run_memory setupAssignments s) x
    indices := ?_
    registers := by intro r hr;exact congrFun (run_reals setupAssignments s) r }
  · simpa [ready,run,setupAssignments,applyAssignment,destination,value] using hP
  · simpa [ready,run,setupAssignments,applyAssignment,destination,value] using hIn
  · simpa [ready,run,setupAssignments,applyAssignment,destination,value] using hOut
  · simp [ready,run,setupAssignments,applyAssignment,destination,value,hIn,Nat.mul_comm]
  · simp [ready,run,setupAssignments,applyAssignment,destination,value,hP,Nat.mul_comm]
  · simp [ready,run,setupAssignments,applyAssignment,destination,value,hSource]
  · simp [ready,run,setupAssignments,applyAssignment,destination,value,hOutput]
  · intro r hr
    apply run_index_outside
    simp [setupAssignments,destination]
    omega

theorem levelProgram_correct (k P M source output strideIn strideOut : ℕ) (hk : 32 ≤ k) (hP : 0 < P)
    (children : ℕ → Polynomial ℂ) (hDegree : ∀ i < 2*M, (children i).degree < (P : WithBot ℕ))
    (hInStride : 2*P ≤ strideIn) (hOutStride : (67*k+4)*P ≤ strideOut)
    (hBefore : source+2*M*strideIn ≤ output) (s : MachineState) (hpc : s.pc = 0)
    (hM : s.indices 2080 = M) (hCapacity : s.indices 2081 = P)
    (hSource : s.indices 2082 = source) (hOutput : s.indices 2083 = output)
    (hIn : s.indices 2084 = strideIn) (hOut : s.indices 2085 = strideOut)
    (hWords : ∀ i < 2*M, ∀ c < P, readComplex s.memory (source+i*strideIn) c = (children i).coeff c) :
    ∃ steps final, execute (levelProgram k) steps s = some final ∧ Halted (levelProgram k) final ∧
      final.pc = (NLAQuotientProductClientBackend.rootProgram k).length+21 ∧
      steps ≤ M*(NLAQuotientProductClientBackend.rootClock k P+12)+11 ∧ final.indices 2086 = M ∧
      final.indices 2090 = source+(2*M)*strideIn ∧ final.indices 2091 = output+M*strideOut ∧
      (∀ i < M, ∀ c < 2*P-1, readComplex final.memory (output+i*strideOut) c =
        (children (2*i)*children (2*i+1)).coeff c) ∧
      (∀ x, x < output ∨ output+M*strideOut ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 2100 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  have hInit := ready_invariant s P source output strideIn strideOut children hCapacity hSource hOutput hIn hOut
  obtain ⟨t,final,he,hpcFinal,hCounter,hLimit,hOne,hInv,ht⟩ :=
    countedLoop_execution_at (levelProgram k) 2086 2087 2088 10 11
      ((NLAQuotientProductClientBackend.rootProgram k).length+21) M (NLAQuotientProductClientBackend.rootClock k P+10)
      (by decide) (by decide) (guard_fetch k) (LevelInvariant s P source output strideIn strideOut children)
      (by
        intro j current hj _ hc hl ho hCurrent
        exact body_execution k P M source output strideIn strideOut j hk hP children hDegree hInStride hOutStride
          hBefore s current hWords hCurrent hj hc hl ho)
      M 0 (ready s) (by omega)
      (by rw [ready,run_pc,hpc];rfl)
      (by simp [ready,run,setupAssignments,applyAssignment,destination,value])
      (by simpa [ready,run,setupAssignments,applyAssignment,destination,value] using hM)
      (by simp [ready,run,setupAssignments,applyAssignment,destination,value]) hInit
  have hTrace : execute (levelProgram k) (10+t) s = some final := by
    rw [execute_add,setup_execute k s hpc,Option.bind_some,he]
  have hHalt : Halted (levelProgram k) final := by
    change (levelProgram k)[final.pc]? = some .halt
    rw [hpcFinal]
    exact halt_fetch k
  refine ⟨10+t,final,hTrace,hHalt,hpcFinal,?_,hCounter,hInv.sourceCursor,hInv.outputCursor,
    hInv.coefficients,hInv.memory,hInv.indices,hInv.registers⟩
  have hCount : NLAQuotientProductClientBackend.rootClock k P+10+2 = NLAQuotientProductClientBackend.rootClock k P+12 := by omega
  rw [hCount] at ht
  omega

theorem levelProgram_in_caller (before after : Program) (stop : Instruction)
    (k P M source output strideIn strideOut : ℕ) (hk : 32 ≤ k) (hP : 0 < P)
    (children : ℕ → Polynomial ℂ) (hDegree : ∀ i < 2*M, (children i).degree < (P : WithBot ℕ))
    (hInStride : 2*P ≤ strideIn) (hOutStride : (67*k+4)*P ≤ strideOut)
    (hBefore : source+2*M*strideIn ≤ output) (s : MachineState) (hpc : s.pc = before.length)
    (hM : s.indices 2080 = M) (hCapacity : s.indices 2081 = P)
    (hSource : s.indices 2082 = source) (hOutput : s.indices 2083 = output)
    (hIn : s.indices 2084 = strideIn) (hOut : s.indices 2085 = strideOut)
    (hWords : ∀ i < 2*M, ∀ c < P, readComplex s.memory (source+i*strideIn) c = (children i).coeff c) :
    ∃ steps final, execute (embedProgram before (levelProgram k) after stop) steps s = some final ∧
      (embedProgram before (levelProgram k) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+((NLAQuotientProductClientBackend.rootProgram k).length+21) ∧
      steps ≤ M*(NLAQuotientProductClientBackend.rootClock k P+12)+11 ∧ final.indices 2086 = M ∧
      final.indices 2090 = source+(2*M)*strideIn ∧ final.indices 2091 = output+M*strideOut ∧
      (∀ i < M, ∀ c < 2*P-1, readComplex final.memory (output+i*strideOut) c =
        (children (2*i)*children (2*i+1)).coeff c) ∧
      (∀ x, x < output ∨ output+M*strideOut ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 2100 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t,result,he,hh,hp,ht,hCounter,hSourceFinal,hOutputFinal,hw,hm,hi,hr⟩ :=
    levelProgram_correct k P M source output strideIn strideOut hk hP children hDegree hInStride hOutStride hBefore
      initial rfl hM hCapacity hSource hOutput hIn hOut hWords
  have hStart : relocateState before.length initial = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before (levelProgram k) after stop t initial result he
  rw [hStart] at hTrace
  exact ⟨t,relocateState before.length result,hTrace,
    embedProgram_halt_target before (levelProgram k) after stop result hh,
    by change before.length+result.pc = _;rw [hp],ht,hCounter,hSourceFinal,hOutputFinal,hw,hm,hi,hr⟩

theorem tree_parent_level_in_caller (before after : Program) (stop : Instruction)
    (k m h M source output strideIn strideOut : ℕ) (hk : 32 ≤ k) (points : ℕ → ℂ)
    (hInStride : 2*(2^h+1) ≤ strideIn) (hOutStride : (67*k+4)*(2^h+1) ≤ strideOut)
    (hBefore : source+2*M*strideIn ≤ output) (s : MachineState) (hpc : s.pc = before.length)
    (hM : s.indices 2080 = M) (hCapacity : s.indices 2081 = 2^h+1)
    (hSource : s.indices 2082 = source) (hOutput : s.indices 2083 = output)
    (hIn : s.indices 2084 = strideIn) (hOut : s.indices 2085 = strideOut)
    (hWords : ∀ i < 2*M, ∀ c < 2^h+1, readComplex s.memory (source+i*strideIn) c =
      (NLAPolynomialProductTreeAlgebra.nodePolynomial m points h i).coeff c) :
    (∀ i < M, (NLAPolynomialProductTreeAlgebra.nodePolynomial m points (h+1) i).Monic ∧
      (NLAPolynomialProductTreeAlgebra.nodePolynomial m points (h+1) i).degree < ((2^(h+1)+1 : ℕ) : WithBot ℕ)) ∧
    ∃ steps final, execute (embedProgram before (levelProgram k) after stop) steps s = some final ∧
      (embedProgram before (levelProgram k) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+((NLAQuotientProductClientBackend.rootProgram k).length+21) ∧
      steps ≤ M*(NLAQuotientProductClientBackend.rootClock k (2^h+1)+12)+11 ∧ final.indices 2086 = M ∧
      final.indices 2090 = source+(2*M)*strideIn ∧ final.indices 2091 = output+M*strideOut ∧
      (∀ i < M, ∀ c < 2^(h+1)+1, readComplex final.memory (output+i*strideOut) c =
        (NLAPolynomialProductTreeAlgebra.nodePolynomial m points (h+1) i).coeff c) ∧
      (∀ x, x < output ∨ output+M*strideOut ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 2100 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  refine ⟨fun i hi => ⟨NLAPolynomialProductTreeAlgebra.nodePolynomial_monic m points (h+1) i,
    NLAPolynomialProductTreeAlgebra.nodePolynomial_degree m points (h+1) i⟩,?_⟩
  have he := levelProgram_in_caller before after stop k (2^h+1) M source output strideIn strideOut hk (Nat.succ_pos _)
    (NLAPolynomialProductTreeAlgebra.nodePolynomial m points h)
    (fun i hi => NLAPolynomialProductTreeAlgebra.nodePolynomial_degree m points h i)
    hInStride hOutStride hBefore s hpc hM hCapacity hSource hOutput hIn hOut hWords
  simpa only [NLAPolynomialProductTreeAlgebra.parent_capacity,
    NLAPolynomialProductTreeAlgebra.nodePolynomial_succ] using he

end NLAFFTClientPolynomialProductTreeLevelProgram
