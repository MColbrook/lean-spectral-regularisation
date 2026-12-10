module

public import SpectralRegularisation.Implementation.GeometricCoefficientScaleMachineWork

@[expose] public section

/-! Complete ordinary-memory execution of the fixed geometric scaler.
Neither a coefficient table nor future powers/states are supplied. The exact
geometric factor is proved from the executed field multiplier recurrence.
No positivity/nonzero premise is needed for the two real scalar inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLAGeometricCoefficientScaleExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAComplexProjectionMemory
  NLAGeometricCoefficientScaleMachine

structure Invariant (N base j : ℕ) (alpha rho : ℝ) (initial s : MachineState) : Prop where
  pc : s.pc=5
  count : s.indices 0=N
  counter : s.indices 1=j
  one : s.indices 2=1
  two : s.indices 3=2
  pointer : s.indices 4=base+2*j
  power : s.registers 2=alpha*rho^j
  step : s.registers 9=rho
  words : ∀ i < j,readComplex s.memory base i=
    readComplex initial.memory base i*((alpha*rho^i:ℝ):ℂ)
  memory_frame : ∀ x,x < base ∨ base+2*j ≤ x → s.memory x=initial.memory x
  index_frame : ∀ i,6 ≤ i → s.indices i=initial.indices i
  real_frame : ∀ i,3 ≤ i → s.registers i=initial.registers i

theorem Invariant.pc_reset {N base j : ℕ} {alpha rho : ℝ} {initial s : MachineState}
    (h : Invariant N base j alpha rho initial s) :
    Invariant N base j alpha rho initial {s with pc:=5} := by
  exact ⟨rfl,h.count,h.counter,h.one,h.two,h.pointer,h.power,h.step,h.words,h.memory_frame,h.index_frame,h.real_frame⟩

theorem next_invariant {N base j : ℕ} {alpha rho : ℝ} {initial s : MachineState}
    (h : Invariant N base j alpha rho initial s) :
    Invariant N base (j+1) alpha rho initial (bodyResult s) := by
  obtain ⟨hPc,hN,hJ,hOne,hTwo,hPointer,hPower,hIndex,hReal⟩:=body_frames s h.one h.two
  have hCurrent : readComplex s.memory base j=readComplex initial.memory base j := by
    apply Complex.ext
    · exact h.memory_frame (base+2*j) (Or.inr le_rfl)
    · exact h.memory_frame (base+2*j+1) (Or.inr (by omega))
  refine ⟨hPc,hN.trans h.count,hJ.trans (congrArg (·+1) h.counter),hOne,hTwo,?_,?_,
    (hReal 9 (by decide)).trans h.step,?_,?_,?_,?_⟩
  · rw [hPointer,h.pointer]
    omega
  · rw [hPower,h.power,h.step,pow_succ]
    ring
  · intro i hi
    by_cases hOld : i < j
    · have hRead : readComplex (bodyResult s).memory base i=readComplex s.memory base i := by
        apply Complex.ext
        · exact body_memory_outside s (base+2*i) (Or.inl (by rw [h.pointer];omega))
        · exact body_memory_outside s (base+2*i+1) (Or.inl (by rw [h.pointer];omega))
      exact hRead.trans (h.words i hOld)
    · have hiJ : i=j := by omega
      subst i
      have hw:=body_word s
      have hw' : readComplex (bodyResult s).memory base j=
          readComplex s.memory base j*(s.registers 2:ℂ) := by
        simpa only [h.pointer,readComplex,Nat.mul_zero,Nat.add_zero] using hw
      rw [hw',hCurrent,h.power]
  · intro x hx
    have hOutside : x < s.indices 4 ∨ s.indices 4+2 ≤ x := by
      rw [h.pointer]
      rcases hx with hx|hx <;> omega
    have hBefore : x < base ∨ base+2*j ≤ x := by rcases hx with hx|hx <;> omega
    exact (body_memory_outside s x hOutside).trans (h.memory_frame x hBefore)
  · intro i hi
    exact (hIndex i hi).trans (h.index_frame i hi)
  · intro i hi
    exact (hReal i hi).trans (h.real_frame i hi)

theorem initial_invariant (N base : ℕ) (alpha rho : ℝ) (initial : MachineState)
    (hN : initial.indices 0=N) (hBase : initial.indices 15=base)
    (hAlpha : initial.registers 8=alpha) (hRho : initial.registers 9=rho) :
    Invariant N base 0 alpha rho initial (ready initial) := by
  obtain ⟨hCount,hCounter,hOne,hTwo,hPointer,hPower,hMemory,hIndex,hReal⟩:=ready_values initial
  refine ⟨rfl,hCount.trans hN,hCounter,hOne,hTwo,?_,?_,(hReal 9 (by decide)).trans hRho,?_,?_,hIndex,hReal⟩
  · simpa only [Nat.mul_zero,Nat.add_zero] using hPointer.trans hBase
  · simpa only [pow_zero,mul_one] using hPower.trans hAlpha
  · intro i hi
    omega
  · intro x _
    exact congrFun hMemory x

theorem scale_loop (N base : ℕ) (alpha rho : ℝ) (initial : MachineState) :
    ∀ remaining j (s : MachineState),j+remaining=N →
      Invariant N base j alpha rho initial s →
      ∃ final,execute scaleProgram (11*remaining+1) s=some final ∧
        Halted scaleProgram final ∧ final.pc=16 ∧
        Invariant N base N alpha rho initial {final with pc:=5} := by
  intro remaining
  induction remaining with
  | zero =>
    intro j s hSum h
    have hJ : j=N := by omega
    have hInv : Invariant N base N alpha rho initial s := by simpa only [hJ] using h
    have hGuard : ¬s.indices 1 < s.indices 0 := by rw [h.counter,h.count];omega
    refine ⟨{s with pc:=16},finish_execute s h.pc hGuard,scale_halted _ rfl,rfl,?_⟩
    exact hInv.pc_reset
  | succ remaining ih =>
    intro j s hSum h
    have hGuard : s.indices 1 < s.indices 0 := by rw [h.counter,h.count];omega
    have hBody:=body_execute s h.pc hGuard h.one h.two
    have hNext:=next_invariant h
    obtain ⟨final,hRun,hHalt,hPc,hFinal⟩:=ih (j+1) (bodyResult s) (by omega) hNext
    refine ⟨final,?_,hHalt,hPc,hFinal⟩
    rw [show 11*(remaining+1)+1=11+(11*remaining+1) by omega,execute_add,hBody,Option.bind_some]
    exact hRun

theorem scaleProgram_correct (N base : ℕ) (alpha rho : ℝ) (initial : MachineState)
    (hpc : initial.pc=0) (hN : initial.indices 0=N) (hBase : initial.indices 15=base)
    (hAlpha : initial.registers 8=alpha) (hRho : initial.registers 9=rho) :
    ∃ final,execute scaleProgram (11*N+6) initial=some final ∧ Halted scaleProgram final ∧
      final.pc=16 ∧ final.indices 0=N ∧ final.indices 1=N ∧ final.indices 15=base ∧
      final.registers 2=alpha*rho^N ∧
      (∀ j < N,readComplex final.memory base j=
        readComplex initial.memory base j*((alpha*rho^j:ℝ):ℂ)) ∧
      (∀ x,x < base ∨ base+2*N ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,6 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,3 ≤ i → final.registers i=initial.registers i) := by
  have hSetup:=NLAGeometricCoefficientScaleMachine.setup_execute initial hpc
  have hInv:=initial_invariant N base alpha rho initial hN hBase hAlpha hRho
  obtain ⟨final,hRun,hHalt,hPc,hFinal⟩:=scale_loop N base alpha rho initial N 0 (ready initial) (by omega) hInv
  refine ⟨final,?_,hHalt,hPc,hFinal.count,hFinal.counter,
    (hFinal.index_frame 15 (by decide)).trans hBase,hFinal.power,hFinal.words,
    hFinal.memory_frame,hFinal.index_frame,hFinal.real_frame⟩
  rw [show 11*N+6=5+(11*N+1) by omega,execute_add,hSetup,Option.bind_some]
  exact hRun

theorem scaleProgram_in_caller (before after : Program) (stop : Instruction)
    (N base : ℕ) (alpha rho : ℝ) (initial : MachineState)
    (hpc : initial.pc=before.length) (hN : initial.indices 0=N) (hBase : initial.indices 15=base)
    (hAlpha : initial.registers 8=alpha) (hRho : initial.registers 9=rho) :
    ∃ final,execute (embedProgram before scaleProgram after stop) (11*N+6) initial=some final ∧
      (embedProgram before scaleProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+16 ∧ final.indices 0=N ∧ final.indices 1=N ∧ final.indices 15=base ∧
      final.registers 2=alpha*rho^N ∧
      (∀ j < N,readComplex final.memory base j=
        readComplex initial.memory base j*((alpha*rho^j:ℝ):ℂ)) ∧
      (∀ x,x < base ∨ base+2*N ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,6 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i,3 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨result,hRun,hHalt,hPc,hCount,hCounter,hSource,hPower,hWords,hMemory,hIndex,hReal⟩:=
    scaleProgram_correct N base alpha rho {initial with pc:=0} rfl hN hBase hAlpha hRho
  have hStart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hAll:=embedProgram_execute before scaleProgram after stop (11*N+6) {initial with pc:=0} result hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length result,hAll,embedProgram_halt_target before _ after stop result hHalt,
    congrArg (before.length+·) hPc,hCount,hCounter,hSource,hPower,hWords,hMemory,hIndex,hReal⟩

end NLAGeometricCoefficientScaleExecution
end
