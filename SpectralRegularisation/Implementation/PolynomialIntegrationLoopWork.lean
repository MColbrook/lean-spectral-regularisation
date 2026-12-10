module

/- The full counted prefix integral, including the actually written zero
   constant, every converted positive denominator and charged final count. -/
public import SpectralRegularisation.Implementation.PolynomialIntegrationMachineWork
public import SpectralRegularisation.Implementation.PolynomialProductTreeLeafLoopWork

@[expose] public section

noncomputable section
namespace NLAPolynomialIntegrationLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAPolynomialIntegrationMachine

structure IntegrationInvariant (initial : MachineState) (source output : ℕ)
    (c : ℕ→ℂ) (j : ℕ) (s : MachineState) : Prop where
  sourceCursor : s.indices 4=source+2*j
  destinationCursor : s.indices 5=output+2*(j+1)
  zero : readComplex s.memory output 0=0
  coefficients : ∀ i<j, readComplex s.memory output (i+1)=c i/((i+1:ℕ):ℂ)
  memory : ∀ z, z<output ∨ output+2*(j+1)≤z → s.memory z=initial.memory z
  indices : ∀ r, 7≤r → s.indices r=initial.indices r
  registers : ∀ r, 3≤r → s.registers r=initial.registers r

theorem inputCoefficient_value (initial s : MachineState) (N source output j : ℕ) (c : ℕ→ℂ)
    (hInv : IntegrationInvariant initial source output c j s) (hj : j<N)
    (hSeparate : source+2*N≤output ∨ output+2*(N+1)≤source)
    (hWords : ∀ i<N, readComplex initial.memory source i=c i) : inputCoefficient s=c j := by
  have hInput : inputCoefficient s=readComplex s.memory source j := by
    simp only [inputCoefficient,hInv.sourceCursor,readComplex]
  rw [hInput]
  have hWord : readComplex s.memory source j=readComplex initial.memory source j := by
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

theorem body_invariant (initial s : MachineState) (N source output j : ℕ) (c : ℕ→ℂ)
    (hInv : IntegrationInvariant initial source output c j s) (hj : j<N) (hCounter : s.indices 1=j)
    (hSeparate : source+2*N≤output ∨ output+2*(N+1)≤source)
    (hWords : ∀ i<N, readComplex initial.memory source i=c i) :
    IntegrationInvariant initial source output c (j+1) (countedLoopBump (bodyResult s) 1 2 11) := by
  have hPoint := inputCoefficient_value initial s N source output j c hInv hj hSeparate hWords
  have hNew : readComplex (bodyResult s).memory output (j+1)=c j/((j+1:ℕ):ℂ) := by
    have h := body_value s
    rw [hInv.destinationCursor,hPoint,hCounter] at h
    simpa only [readComplex,Nat.mul_zero,Nat.add_zero] using h
  have hFrame := body_memory s
  rw [hInv.destinationCursor] at hFrame
  have hLow : ∀ z, z<output+2*(j+1) → (bodyResult s).memory z=s.memory z :=
    fun z hz => hFrame z (Or.inl hz)
  refine {
    sourceCursor := ?_
    destinationCursor := ?_
    zero := ?_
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
    ring
  · exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory (bodyResult s).memory output (j+1)
      (output+2*(j+1)) hLow le_rfl 0 (by omega)).trans hInv.zero
  · intro i hi
    change readComplex (bodyResult s).memory output (i+1)=_
    by_cases hOld : i<j
    · exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory (bodyResult s).memory output (j+1)
        (output+2*(j+1)) hLow le_rfl (i+1) (by omega)).trans (hInv.coefficients i hOld)
    · have hij : i=j := by omega
      subst i
      exact hNew
  · intro z hz
    change (bodyResult s).memory z=initial.memory z
    exact (hFrame z (by omega)).trans (hInv.memory z (by omega))
  · intro r hr
    have hBump : (countedLoopBump (bodyResult s) 1 2 11).indices r=(bodyResult s).indices r := by
      simp [countedLoopBump,Function.update_of_ne (by omega : r≠1)]
    exact hBump.trans ((body_indices s r (by omega) (by omega) (by omega)).trans (hInv.indices r hr))
  · intro r hr
    exact (body_registers s r hr).trans (hInv.registers r hr)

theorem ready_invariant (s : MachineState) (source output : ℕ) (c : ℕ→ℂ)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    IntegrationInvariant s source output c 0 (ready s) := by
  refine {
    sourceCursor := by simp [ready,hSource]
    destinationCursor := by simp [ready,hOutput]
    zero := by simpa only [hOutput] using setup_zero s
    coefficients := by intro i hi;omega
    memory := ?_
    indices := ?_
    registers := ?_ }
  · intro z hz
    exact setup_memory s z (by simpa only [hOutput,Nat.zero_add,Nat.zero_mul] using hz)
  · intro r hr
    simp [ready,Function.update_of_ne (by omega : r≠1),Function.update_of_ne (by omega : r≠2),
      Function.update_of_ne (by omega : r≠3),Function.update_of_ne (by omega : r≠6),
      Function.update_of_ne (by omega : r≠4),Function.update_of_ne (by omega : r≠5)]
  · intro r hr
    simp [ready,Function.update_of_ne (by omega : r≠0)]

theorem body_execution (initial s : MachineState) (N source output j : ℕ) (c : ℕ→ℂ)
    (hInv : IntegrationInvariant initial source output c j s) (hj : j<N)
    (hCounter : s.indices 1=j) (hLimit : s.indices 0=N) (hOne : s.indices 2=1)
    (hSeparate : source+2*N≤output ∨ output+2*(N+1)≤source)
    (hWords : ∀ i<N, readComplex initial.memory source i=c i) :
    ∃ ticks final, execute integrationProgram ticks {s with pc := 12}=some final ∧ ticks≤12 ∧
      integrationProgram[final.pc]?=some (.indexAdd 1 1 2 11) ∧
      final.indices 1=j ∧ final.indices 0=N ∧ final.indices 2=1 ∧
      IntegrationInvariant initial source output c (j+1) (countedLoopBump final 1 2 11) := by
  refine ⟨12,bodyResult s,body_execute {s with pc := 12} rfl hOne,le_rfl,increment_fetch,?_,?_,?_,
    body_invariant initial s N source output j c hInv hj hCounter hSeparate hWords⟩
  · exact (body_indices s 1 (by decide) (by decide) (by decide)).trans hCounter
  · exact (body_indices s 0 (by decide) (by decide) (by decide)).trans hLimit
  · exact (body_indices s 2 (by decide) (by decide) (by decide)).trans hOne

theorem integrationProgram_correct (N source output : ℕ) (c : ℕ→ℂ)
    (hSeparate : source+2*N≤output ∨ output+2*(N+1)≤source) (s : MachineState)
    (hpc : s.pc=0) (hCount : s.indices 0=N) (hSource : s.indices 15=source) (hOutput : s.indices 16=output)
    (hWords : ∀ i<N, readComplex s.memory source i=c i) :
    ∃ ticks final, execute integrationProgram ticks s=some final ∧ Halted integrationProgram final ∧
      final.pc=26 ∧ ticks≤14*N+13 ∧ final.indices 0=N+1 ∧ readComplex final.memory output 0=0 ∧
      (∀ i<N, readComplex final.memory output (i+1)=c i/((i+1:ℕ):ℂ)) ∧
      (∀ z, z<output ∨ output+2*(N+1)≤z → final.memory z=s.memory z) ∧
      (∀ r, 7≤r → final.indices r=s.indices r) ∧ (∀ r, 3≤r → final.registers r=s.registers r) := by
  have hInit := ready_invariant s source output c hSource hOutput
  obtain ⟨t,atCount,he,hpCount,hCounter,hLimit,hOne,hInv,ht⟩ :=
    countedLoop_execution_at integrationProgram 1 0 2 11 12 25 N 12
      (by decide) (by decide) guard_fetch (IntegrationInvariant s source output c)
      (by
        intro j current hj _ hc hl ho hCurrent
        exact body_execution s current N source output j c hCurrent hj hc hl ho hSeparate hWords)
      N 0 (ready s) (by omega) rfl (by simp [ready]) (by simpa [ready] using hCount) (by simp [ready]) hInit
  have hTrace : execute integrationProgram (11+t+1) s=some (converted atCount) := by
    rw [execute_add,execute_add,NLAPolynomialIntegrationMachine.setup_execute s hpc,
      Option.bind_some,he,Option.bind_some,count_execute atCount hpCount]
  refine ⟨11+t+1,converted atCount,hTrace,halt_fetch,rfl,by omega,?_,hInv.zero,hInv.coefficients,hInv.memory,?_,hInv.registers⟩
  · simp [converted,hLimit,hOne]
  · intro r hr
    exact (show (converted atCount).indices r=atCount.indices r by
      simp [converted,Function.update_of_ne (by omega : r≠0)]).trans (hInv.indices r hr)

end NLAPolynomialIntegrationLoop
