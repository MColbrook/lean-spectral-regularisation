module

public import SpectralRegularisation.Implementation.BalancedRecoveryMonomialProgramWork

@[expose] public section

/-! Actual initialization of the cluster factor; k0 produces the constant1. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryMonomialExecution
open Polynomial DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAPolynomialDegree NLABalancedRecoveryMonomialProgram

theorem monomialProgram_correct (k B : ℕ) (s : MachineState) (hpc : s.pc=0)
    (hk : s.indices 32009=k) (hB : s.indices 32003=B) :
    ∃ ticks final,execute monomialProgram ticks s=some final ∧ Halted monomialProgram final ∧
      ticks ≤ 8*(k+1)+25 ∧ final.indices 0=k+1 ∧ final.indices 16=B ∧
      final.indices 17=B+2*(k+1) ∧ final.indices 32003=B+2*(k+1) ∧
      (∀ i<k+1,readComplex final.memory B i=(X^k:ℂ[X]).coeff i) ∧
      (∀ x,x<B ∨ B+2*(k+1) ≤ x → final.memory x=s.memory x) ∧
      (∀ i,4 ≤ i → i∉privateIndices → final.indices i=s.indices i) ∧
      (∀ i,1 ≤ i → final.registers i=s.registers i) := by
  let a:=run setupAssignments {s with pc:=0}
  obtain ⟨ha0,ha16,ha49,ha45,ha46,haz,hat,haMem,haReal⟩:=setup_values k B s hk hB
  obtain ⟨haRun,haHalt,_⟩:=program_correct setupAssignments {s with pc:=0} rfl
  obtain ⟨tz,v,hvRun,hvHalt,hvPC,hvZero,hvMem,hv0,hvIdx,hvReal,hvClock⟩:=
    NLAZeroWordArray.zeroProgram_correct (2*(k+1)) B {a with pc:=0} rfl ha0 ha16
  have hv49 : v.indices 32049=B+2*k := by rw [hvIdx 32049 (by decide)];exact ha49
  let w:=marked {v with pc:=0}
  obtain ⟨hwRun,hwHalt,hwIdx,hwReal⟩:=mark_execute {v with pc:=0} rfl
  have hwWords:=mark_words k B {v with pc:=0} hv49 hvZero
  have hw45 : w.indices 32045=B := by rw [hwIdx,hvIdx 32045 (by decide)];exact ha45
  have hw46 : w.indices 32046=k+1 := by rw [hwIdx,hvIdx 32046 (by decide)];exact ha46
  have hwz : w.indices 32013=0 := by rw [hwIdx,hvIdx 32013 (by decide)];exact haz
  have hwt : w.indices 32015=2 := by rw [hwIdx,hvIdx 32015 (by decide)];exact hat
  let z:=run finishAssignments {w with pc:=0}
  obtain ⟨hz0,hz16,hz17,hzB,hzMem,hzReal⟩:=finish_values k B w hw45 hw46 hwz hwt
  obtain ⟨hzRun,hzHalt,_⟩:=program_correct finishAssignments {w with pc:=0} rfl
  have hTrace : ChainExecution sources s (9+1+(tz+1+(2+1+(5+1+0)))) z := by
    exact ChainExecution.cons _ _ _ _ _ _ _ (by simpa [setupAssignments] using haRun) haHalt
      (ChainExecution.cons _ _ _ _ _ _ _ hvRun hvHalt
      (ChainExecution.cons _ _ _ _ _ _ _ hwRun hwHalt
      (ChainExecution.cons _ _ _ _ _ _ _ (by simpa [finishAssignments] using hzRun) hzHalt (ChainExecution.nil z))))
  let final:MachineState:={z with pc:=size}
  have hRun:=monomial_trace_executes s z _ hTrace
  have hs0 : {s with pc:=0}=s := by rw [←hpc]
  rw [hs0] at hRun
  refine ⟨_,final,hRun,monomial_halted final rfl,?_,hz0,hz16,hz17,hzB,?_,?_,?_,?_⟩
  · omega
  · intro i hi;change readComplex z.memory B i=_;rw [hzMem];exact hwWords i hi
  · intro x hx;change z.memory x=s.memory x
    rw [hzMem]
    change (Function.update v.memory (v.indices 32049) 1) x=s.memory x
    have hn : x≠v.indices 32049 := by rw [hv49];omega
    rw [Function.update_of_ne hn,hvMem x hx,haMem]
  · intro i hi hn;change z.indices i=s.indices i
    rw [assignment_frame finishAssignments (Or.inr rfl) _ i hn,hwIdx,hvIdx i hi,
      assignment_frame setupAssignments (Or.inl rfl) _ i hn]
  · intro i hi;change z.registers i=s.registers i
    rw [hzReal,hwReal i hi,hvReal i hi,haReal]

end NLABalancedRecoveryMonomialExecution
end
