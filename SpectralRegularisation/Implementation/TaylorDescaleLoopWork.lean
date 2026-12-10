module

/- Every reverse extraction/factorial division iteration, full ordinary
   execution including count0, derived nonzero divisors, frames and clock. -/
public import SpectralRegularisation.Implementation.TaylorDescaleMachineWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace NLATaylorDescaleLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree NLATaylorDescaleMachine
open NLATaylorFactorialAlgebra

structure DescaleInvariant (initial : MachineState) (N source output : ℕ) (a : ℕ → ℂ)
    (j : ℕ) (s : MachineState) : Prop where
  two : s.indices 3=2
  sourceCursor : s.indices 4=source+2*(N-1)-2*j
  destinationCursor : s.indices 5=output+2*j
  factorial : s.registers 0=(j.factorial:ℝ)
  coefficients : ∀ i < j, readComplex s.memory output i=a (N-1-i)/factorialScalar i
  memory : ∀ x, x < output ∨ output+2*N ≤ x → s.memory x=initial.memory x
  indices : ∀ r, 9 ≤ r → s.indices r=initial.indices r
  registers : ∀ r, 4 ≤ r → s.registers r=initial.registers r

theorem inputCoefficient_value (initial s : MachineState) (N source output j : ℕ) (a : ℕ → ℂ)
    (hInv : DescaleInvariant initial N source output a j s) (hj : j < N)
    (hSeparate : source+2*N ≤ output ∨ output+2*N ≤ source)
    (hWords : ∀ i < N, readComplex initial.memory source i=a i) :
    inputCoefficient s=a (N-1-j) := by
  have hCursor : s.indices 4=source+2*(N-1-j) := by rw [hInv.sourceCursor];omega
  have hInput : inputCoefficient s=readComplex s.memory source (N-1-j) := by
    simp only [inputCoefficient,hCursor,readComplex]
  rw [hInput]
  have hWord : readComplex s.memory source (N-1-j)=readComplex initial.memory source (N-1-j) := by
    apply Complex.ext
    · apply hInv.memory
      rcases hSeparate with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · apply hInv.memory
      rcases hSeparate with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  exact hWord.trans (hWords (N-1-j) (by omega))

theorem body_invariant (initial s : MachineState) (N source output j : ℕ) (a : ℕ → ℂ)
    (hInv : DescaleInvariant initial N source output a j s) (hj : j < N) (hCounter : s.indices 1=j)
    (hSeparate : source+2*N ≤ output ∨ output+2*N ≤ source)
    (hWords : ∀ i < N, readComplex initial.memory source i=a i) :
    DescaleInvariant initial N source output a (j+1) (countedLoopBump (bodyResult s) 1 2 9) := by
  have hNonzero : s.registers 0≠0 := by
    rw [hInv.factorial]
    exact_mod_cast Nat.factorial_ne_zero j
  have hInput := inputCoefficient_value initial s N source output j a hInv hj hSeparate hWords
  have hNew : readComplex (bodyResult s).memory output j=a (N-1-j)/factorialScalar j := by
    have h := body_value s hNonzero
    rw [hInv.destinationCursor,hInput,hInv.factorial] at h
    simpa only [readComplex,Nat.mul_zero,Nat.add_zero,factorialScalar,Complex.ofReal_natCast] using h
  have hOld : ∀ i < j, readComplex (bodyResult s).memory output i=readComplex s.memory output i := by
    intro i hi
    apply Complex.ext
    · apply body_memory
      rw [hInv.destinationCursor]
      exact Or.inl (by omega)
    · apply body_memory
      rw [hInv.destinationCursor]
      exact Or.inl (by omega)
  refine {
    two := by simpa [countedLoopBump] using
      (body_indices s 3 (by decide) (by decide) (by decide)).trans hInv.two
    sourceCursor := ?_
    destinationCursor := ?_
    factorial := ?_
    coefficients := ?_
    memory := ?_
    indices := ?_
    registers := ?_ }
  · change s.indices 4-2=source+2*(N-1)-2*(j+1)
    rw [hInv.sourceCursor]
    omega
  · change s.indices 5+2=output+2*(j+1)
    rw [hInv.destinationCursor]
    ring
  · change (bodyResult s).registers 0=((j+1).factorial:ℝ)
    rw [body_factorial,hInv.factorial,hCounter,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  · intro i hi
    change readComplex (bodyResult s).memory output i=_
    by_cases hOldIndex : i < j
    · exact (hOld i hOldIndex).trans (hInv.coefficients i hOldIndex)
    · have hij : i=j := by omega
      subst i
      exact hNew
  · intro x hx
    change (bodyResult s).memory x=initial.memory x
    exact (body_memory s x (by rw [hInv.destinationCursor];omega)).trans (hInv.memory x hx)
  · intro r hr
    have hBump : (countedLoopBump (bodyResult s) 1 2 9).indices r=(bodyResult s).indices r := by
      simp [countedLoopBump,Function.update_of_ne (by omega : r≠1)]
    exact hBump.trans ((body_indices s r (by omega) (by omega) (by omega)).trans (hInv.indices r hr))
  · intro r hr
    exact (body_registers s r hr).trans (hInv.registers r hr)

theorem ready_invariant (s : MachineState) (N source output : ℕ) (a : ℕ → ℂ)
    (hN : s.indices 0=N) (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    DescaleInvariant s N source output a 0 (ready s) := by
  refine {
    two := by simp [ready]
    sourceCursor := by simp [ready,hN,hSource]
    destinationCursor := by simp [ready,hOutput]
    factorial := by simp [ready]
    coefficients := by intro i hi;omega
    memory := by intro x hx;rfl
    indices := ?_
    registers := ?_ }
  · intro r hr
    simp [ready,Function.update_of_ne (by omega : r≠1),Function.update_of_ne (by omega : r≠2),
      Function.update_of_ne (by omega : r≠3),Function.update_of_ne (by omega : r≠4),
      Function.update_of_ne (by omega : r≠5),Function.update_of_ne (by omega : r≠7),
      Function.update_of_ne (by omega : r≠8)]
  · intro r hr
    simp [ready,Function.update_of_ne (by omega : r≠0)]

theorem body_execution (initial s : MachineState) (N source output j : ℕ) (a : ℕ → ℂ)
    (hInv : DescaleInvariant initial N source output a j s) (hj : j < N)
    (hCounter : s.indices 1=j) (hLimit : s.indices 0=N) (hOne : s.indices 2=1)
    (hSeparate : source+2*N ≤ output ∨ output+2*N ≤ source)
    (hWords : ∀ i < N, readComplex initial.memory source i=a i) :
    ∃ ticks final, execute descaleProgram ticks {s with pc := 10}=some final ∧ ticks ≤ 14 ∧
      descaleProgram[final.pc]?=some (.indexAdd 1 1 2 9) ∧
      final.indices 1=j ∧ final.indices 0=N ∧ final.indices 2=1 ∧
      DescaleInvariant initial N source output a (j+1) (countedLoopBump final 1 2 9) := by
  have hNonzero : s.registers 0≠0 := by rw [hInv.factorial];exact_mod_cast Nat.factorial_ne_zero j
  refine ⟨14,bodyResult s,body_execute {s with pc := 10} rfl hOne hInv.two hNonzero,le_rfl,increment_fetch,?_,?_,?_,
    body_invariant initial s N source output j a hInv hj hCounter hSeparate hWords⟩
  · exact (body_indices s 1 (by decide) (by decide) (by decide)).trans hCounter
  · exact (body_indices s 0 (by decide) (by decide) (by decide)).trans hLimit
  · exact (body_indices s 2 (by decide) (by decide) (by decide)).trans hOne

theorem descaleProgram_correct (N source output : ℕ) (a : ℕ → ℂ)
    (hSeparate : source+2*N ≤ output ∨ output+2*N ≤ source) (initial : MachineState)
    (hpc : initial.pc=0) (hN : initial.indices 0=N) (hSource : initial.indices 15=source)
    (hOutput : initial.indices 16=output) (hWords : ∀ i < N, readComplex initial.memory source i=a i) :
    ∃ ticks final, execute descaleProgram ticks initial=some final ∧ Halted descaleProgram final ∧
      final.pc=25 ∧ ticks ≤ 16*N+10 ∧ final.indices 0=N ∧
      (∀ i < N, readComplex final.memory output i=a (N-1-i)/factorialScalar i) ∧
      (∀ x, x < output ∨ output+2*N ≤ x → final.memory x=initial.memory x) ∧
      (∀ r, 9 ≤ r → final.indices r=initial.indices r) ∧
      (∀ r, 4 ≤ r → final.registers r=initial.registers r) := by
  have hInit := ready_invariant initial N source output a hN hSource hOutput
  obtain ⟨t,final,he,hpcFinal,hCounter,hLimit,hOne,hInv,ht⟩ :=
    countedLoop_execution_at descaleProgram 1 0 2 9 10 25 N 14 (by decide) (by decide)
      guard_fetch (DescaleInvariant initial N source output a)
      (by
        intro j current hj _ hc hl ho hCurrent
        exact body_execution initial current N source output j a hCurrent hj hc hl ho hSeparate hWords)
      N 0 (ready initial) (by omega) rfl (by simp [ready]) (by simpa [ready] using hN)
      (by simp [ready]) hInit
  have hHalted : Halted descaleProgram final := by
    change descaleProgram[final.pc]?=some .halt
    rw [hpcFinal]
    exact halt_fetch
  have hTrace : execute descaleProgram (9+t) initial=some final := by
    rw [execute_add,NLATaylorDescaleMachine.setup_execute initial hpc,Option.bind_some,he]
  exact ⟨9+t,final,hTrace,hHalted,hpcFinal,by omega,hLimit,hInv.coefficients,hInv.memory,hInv.indices,hInv.registers⟩

end NLATaylorDescaleLoop
end
