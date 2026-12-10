module

/- All factorial/exponential scaling iterations, including reverse writes,
   actual positive counter conversions, all values/frames and linear clock. -/
public import SpectralRegularisation.Implementation.TaylorScalingMachineWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace NLATaylorScalingLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree NLATaylorScalingMachine
open NLATaylorFactorialAlgebra

structure ScalingInvariant (initial : MachineState) (N source F G : ℕ)
    (a : ℕ → ℂ) (c : ℂ) (j : ℕ) (s : MachineState) : Prop where
  two : s.indices 3=2
  sourceCursor : s.indices 4=source+2*j
  reverseCursor : s.indices 5=F+2*(N-1)-2*j
  forwardCursor : s.indices 6=G+2*j
  factorial : s.registers 0=(j.factorial:ℝ)
  exponential : currentExponential s=exponentialCoeff c j
  center_eq : center s=c
  reversed : ∀ i < j, readComplex s.memory F (N-1-i)=a i*factorialScalar i
  forward : ∀ i < j, readComplex s.memory G i=exponentialCoeff c i
  memory : ∀ x, (x < F ∨ F+2*N ≤ x) → (x < G ∨ G+2*N ≤ x) → s.memory x=initial.memory x
  indices : ∀ r, 9 ≤ r → s.indices r=initial.indices r
  registers : ∀ r, 9 ≤ r → s.registers r=initial.registers r

theorem inputCoefficient_value (initial s : MachineState) (N source F G j : ℕ) (a : ℕ → ℂ) (c : ℂ)
    (hInv : ScalingInvariant initial N source F G a c j s) (hj : j < N)
    (hSF : source+2*N ≤ F) (hFG : F+2*N ≤ G)
    (hWords : ∀ i < N, readComplex initial.memory source i=a i) : inputCoefficient s=a j := by
  have hInput : inputCoefficient s=readComplex s.memory source j := by
    simp only [inputCoefficient,hInv.sourceCursor,readComplex]
  rw [hInput]
  have hWord : readComplex s.memory source j=readComplex initial.memory source j := by
    apply Complex.ext
    · exact hInv.memory _ (Or.inl (by omega)) (Or.inl (by omega))
    · exact hInv.memory _ (Or.inl (by omega)) (Or.inl (by omega))
  exact hWord.trans (hWords j hj)

theorem body_invariant (initial s : MachineState) (N source F G j : ℕ) (a : ℕ → ℂ) (c : ℂ)
    (hInv : ScalingInvariant initial N source F G a c j s) (hj : j < N) (hCounter : s.indices 1=j)
    (hSF : source+2*N ≤ F) (hFG : F+2*N ≤ G)
    (hWords : ∀ i < N, readComplex initial.memory source i=a i) :
    ScalingInvariant initial N source F G a c (j+1) (countedLoopBump (bodyResult s) 1 2 12) := by
  have hReverse : s.indices 5=F+2*(N-1-j) := by rw [hInv.reverseCursor];omega
  have hForward := hInv.forwardCursor
  have hPoint := inputCoefficient_value initial s N source F G j a c hInv hj hSF hFG hWords
  have hSeparate : s.indices 5+2 ≤ s.indices 6 := by rw [hReverse,hForward];omega
  have hNewF : readComplex (bodyResult s).memory F (N-1-j)=a j*factorialScalar j := by
    have h := body_reverse_value s (Or.inl hSeparate)
    rw [hReverse,hPoint,hInv.factorial] at h
    simpa only [readComplex,Nat.mul_zero,Nat.add_zero,factorialScalar,Complex.ofReal_natCast] using h
  have hNewG : readComplex (bodyResult s).memory G j=exponentialCoeff c j := by
    have h := body_forward_value s
    rw [hForward,hInv.exponential] at h
    simpa only [readComplex,Nat.mul_zero,Nat.add_zero] using h
  have hOldF : ∀ i < j, readComplex (bodyResult s).memory F (N-1-i)=readComplex s.memory F (N-1-i) := by
    intro i hi
    apply Complex.ext
    · apply body_memory <;> simp only [hReverse,hForward] <;> omega
    · apply body_memory <;> simp only [hReverse,hForward] <;> omega
  have hOldG : ∀ i < j, readComplex (bodyResult s).memory G i=readComplex s.memory G i := by
    intro i hi
    apply Complex.ext
    · apply body_memory <;> simp only [hReverse,hForward] <;> omega
    · apply body_memory <;> simp only [hReverse,hForward] <;> omega
  refine {
    two := by simpa [countedLoopBump] using
      (body_indices s 3 (by decide) (by decide) (by decide) (by decide)).trans hInv.two
    sourceCursor := ?_
    reverseCursor := ?_
    forwardCursor := ?_
    factorial := ?_
    exponential := ?_
    center_eq := ?_
    reversed := ?_
    forward := ?_
    memory := ?_
    indices := ?_
    registers := ?_ }
  · simp only [countedLoopBump,bodyResult,updated,written,scaled,loaded,Function.update_apply]
    norm_num
    rw [hInv.sourceCursor]
    ring
  · change s.indices 5-2=F+2*(N-1)-2*(j+1)
    rw [hInv.reverseCursor]
    omega
  · change s.indices 6+2=G+2*(j+1)
    rw [hForward]
    ring
  · change (bodyResult s).registers 0=((j+1).factorial:ℝ)
    rw [body_factorial,hInv.factorial,hCounter,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  · change currentExponential (bodyResult s)=exponentialCoeff c (j+1)
    rw [body_exponential,hInv.exponential,hInv.center_eq,hCounter,exponentialCoeff_succ]
  · apply Complex.ext
    · exact (body_registers s 10 (by decide)).trans (congrArg Complex.re hInv.center_eq)
    · exact (body_registers s 11 (by decide)).trans (congrArg Complex.im hInv.center_eq)
  · intro i hi
    change readComplex (bodyResult s).memory F (N-1-i)=_
    by_cases hOld : i < j
    · exact (hOldF i hOld).trans (hInv.reversed i hOld)
    · have hij : i=j := by omega
      subst i
      exact hNewF
  · intro i hi
    change readComplex (bodyResult s).memory G i=_
    by_cases hOld : i < j
    · exact (hOldG i hOld).trans (hInv.forward i hOld)
    · have hij : i=j := by omega
      subst i
      exact hNewG
  · intro x hxF hxG
    change (bodyResult s).memory x=initial.memory x
    exact (body_memory s x (by rw [hReverse];omega) (by rw [hForward];omega)).trans (hInv.memory x hxF hxG)
  · intro r hr
    have hBump : (countedLoopBump (bodyResult s) 1 2 12).indices r=(bodyResult s).indices r := by
      simp [countedLoopBump,Function.update_of_ne (by omega : r≠1)]
    exact hBump.trans ((body_indices s r (by omega) (by omega) (by omega) (by omega)).trans (hInv.indices r hr))
  · intro r hr
    exact (body_registers s r hr).trans (hInv.registers r hr)

theorem ready_invariant (s : MachineState) (N source F G : ℕ) (a : ℕ → ℂ) (c : ℂ)
    (hN : s.indices 0=N) (hSource : s.indices 15=source)
    (hF : s.indices 16=F) (hG : s.indices 17=G) (hCenter : center s=c) :
    ScalingInvariant s N source F G a c 0 (ready s) := by
  refine {
    two := by simp [ready]
    sourceCursor := by simp [ready,hSource]
    reverseCursor := by simp [ready,hN,hF]
    forwardCursor := by simp [ready,hG]
    factorial := by simp [ready]
    exponential := by
      change (⟨1,0⟩:ℂ)=exponentialCoeff c 0
      rw [exponentialCoeff_zero]
      rfl
    center_eq := by simpa [center,ready] using hCenter
    reversed := by intro i hi;omega
    forward := by intro i hi;omega
    memory := by intro x hxF hxG;rfl
    indices := ?_
    registers := ?_ }
  · intro r hr
    simp [ready,Function.update_of_ne (by omega : r≠1),Function.update_of_ne (by omega : r≠2),
      Function.update_of_ne (by omega : r≠3),Function.update_of_ne (by omega : r≠4),
      Function.update_of_ne (by omega : r≠5),Function.update_of_ne (by omega : r≠6),
      Function.update_of_ne (by omega : r≠7),Function.update_of_ne (by omega : r≠8)]
  · intro r hr
    simp [ready,Function.update_of_ne (by omega : r≠0),Function.update_of_ne (by omega : r≠1),
      Function.update_of_ne (by omega : r≠2)]

theorem body_execution (initial s : MachineState) (N source F G j : ℕ) (a : ℕ → ℂ) (c : ℂ)
    (hInv : ScalingInvariant initial N source F G a c j s) (hj : j < N)
    (hCounter : s.indices 1=j) (hLimit : s.indices 0=N) (hOne : s.indices 2=1) (hTwo : s.indices 3=2)
    (hSF : source+2*N ≤ F) (hFG : F+2*N ≤ G)
    (hWords : ∀ i < N, readComplex initial.memory source i=a i) :
    ∃ ticks final, execute scalingProgram ticks {s with pc := 13}=some final ∧ ticks ≤ 26 ∧
      scalingProgram[final.pc]?=some (.indexAdd 1 1 2 12) ∧
      final.indices 1=j ∧ final.indices 0=N ∧ final.indices 2=1 ∧
      ScalingInvariant initial N source F G a c (j+1) (countedLoopBump final 1 2 12) := by
  refine ⟨26,bodyResult s,body_execute {s with pc := 13} rfl hOne hTwo,le_rfl,increment_fetch,?_,?_,?_,
    body_invariant initial s N source F G j a c hInv hj hCounter hSF hFG hWords⟩
  · exact (body_indices s 1 (by decide) (by decide) (by decide) (by decide)).trans hCounter
  · exact (body_indices s 0 (by decide) (by decide) (by decide) (by decide)).trans hLimit
  · exact (body_indices s 2 (by decide) (by decide) (by decide) (by decide)).trans hOne

theorem scalingProgram_correct (N source F G : ℕ) (a : ℕ → ℂ) (c : ℂ)
    (hSF : source+2*N ≤ F) (hFG : F+2*N ≤ G) (initial : MachineState)
    (hpc : initial.pc=0) (hN : initial.indices 0=N) (hSource : initial.indices 15=source)
    (hF : initial.indices 16=F) (hG : initial.indices 17=G) (hCenter : center initial=c)
    (hWords : ∀ i < N, readComplex initial.memory source i=a i) :
    ∃ ticks final, execute scalingProgram ticks initial=some final ∧ Halted scalingProgram final ∧
      final.pc=40 ∧ ticks ≤ 28*N+13 ∧ final.indices 0=N ∧
      (∀ i < N, readComplex final.memory F (N-1-i)=a i*factorialScalar i) ∧
      (∀ i < N, readComplex final.memory G i=exponentialCoeff c i) ∧
      (∀ x, (x < F ∨ F+2*N ≤ x) → (x < G ∨ G+2*N ≤ x) → final.memory x=initial.memory x) ∧
      (∀ r, 9 ≤ r → final.indices r=initial.indices r) ∧
      (∀ r, 9 ≤ r → final.registers r=initial.registers r) := by
  have hInit := ready_invariant initial N source F G a c hN hSource hF hG hCenter
  obtain ⟨t,final,he,hpcFinal,hCounter,hLimit,hOne,hInv,ht⟩ :=
    countedLoop_execution_at scalingProgram 1 0 2 12 13 40 N 26 (by decide) (by decide)
      guard_fetch (ScalingInvariant initial N source F G a c)
      (by
        intro j current hj _ hc hl ho hCurrent
        exact body_execution initial current N source F G j a c hCurrent hj hc hl ho hCurrent.two hSF hFG hWords)
      N 0 (ready initial) (by omega) rfl (by simp [ready]) (by simpa [ready] using hN)
      (by simp [ready]) hInit
  have hHalted : Halted scalingProgram final := by
    change scalingProgram[final.pc]?=some .halt
    rw [hpcFinal]
    exact halt_fetch
  have hTrace : execute scalingProgram (12+t) initial=some final := by
    rw [execute_add,NLATaylorScalingMachine.setup_execute initial hpc,Option.bind_some,he]
  exact ⟨12+t,final,hTrace,hHalted,hpcFinal,by omega,hLimit,hInv.reversed,hInv.forward,hInv.memory,hInv.indices,hInv.registers⟩

end NLATaylorScalingLoop
end
