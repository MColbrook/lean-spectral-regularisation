module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterArgumentsWork

@[expose] public section

/-! Actual initialization and stopping-branch weight multiplication for
the outer controller. Identity coefficients and the scalar 1 are written
by instructions; no prepared transform or weight table is an input. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterInitial
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAPolynomialFullGcdOuterProgram NLAPolynomialFullGcdOuterArguments
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

def initialRealResult (s : MachineState) : MachineState :=
  {s with pc:=2,registers:=Function.update (Function.update s.registers 64 1) 65 0}

def initializeProgram : Program := sequence (program initialAssignments)
  (sequence initialReals NLAPolynomialTransformScalarWriter.identityProgram)

theorem initialReals_correct (s : MachineState) (hpc : s.pc=0) :
    execute initialReals 2 s=some (initialRealResult s) ∧ Halted initialReals (initialRealResult s) := by
  constructor
  · simp [execute,step,initialReals,initialRealResult,hpc]
  · rfl

theorem initializeProgram_correct (initial : MachineState) (hpc : initial.pc=0) :
    ∃ final,execute initializeProgram 45 initial=some final ∧ Halted initializeProgram final ∧
      (∀ i, i ≠ 2  →  i ≠ 3  →  i ≠ 4  →  final.indices i=(run initialAssignments initial).indices i) ∧
      TransformWords final.memory (initial.indices 2004) 1 NLAPolynomialHalfGcdAlgebra.identity ∧
      word final 64 65=1 ∧
      (∀ x, x < initial.indices 2004 ∨ initial.indices 2004+8 ≤ x  →  final.memory x=initial.memory x) ∧
      (∀ i : ℕ, 15060  ≤  i  →  final.indices i=initial.indices i) ∧
      (∀ i : ℕ, 66  ≤  i  →  final.registers i=initial.registers i) := by
  let ready:=run initialAssignments initial
  let weighted:=initialRealResult {ready with pc:=0}
  obtain ⟨ec,hc,_⟩:=program_correct initialAssignments initial hpc
  have ew:=initialReals_correct {ready with pc:=0} rfl
  obtain ⟨out,ei,hi,pcI,tWords,memI,ixI,regI⟩:=
    NLAPolynomialTransformScalarWriter.identityProgram_correct {weighted with pc:=0} rfl
  have middle:=sequence_execute initialReals NLAPolynomialTransformScalarWriter.identityProgram
    2 27 {ready with pc:=0} weighted out ew.1 ew.2 ei hi
  have all:=sequence_execute (program initialAssignments)
    (sequence initialReals NLAPolynomialTransformScalarWriter.identityProgram)
    initialAssignments.length (2+1+27) initial ready _ ec hc middle.1 middle.2
  refine ⟨_,?_,all.2,?_,?_,?_,?_,?_,?_⟩
  · simpa only [initializeProgram,initialAssignments,List.length_cons,List.length_nil] using all.1
  · intro i h2 h3 h4
    exact ixI i h2 h3 h4
  · have pointer : weighted.indices 1400=initial.indices 2004 :=
      (initial_values initial).2.2.2.2.2.2.2.2.2.2.2.2.2
    change TransformWords out.memory (initial.indices 2004) 1 NLAPolynomialHalfGcdAlgebra.identity
    simpa only [pointer] using tWords
  · apply Complex.ext
    · change out.registers 64=1
      rw [regI 64 (by decide)]
      simp [weighted,initialRealResult]
    · change out.registers 65=0
      rw [regI 65 (by decide)]
      simp [weighted,initialRealResult]
  · intro x hx
    change out.memory x=initial.memory x
    have pointer : weighted.indices 1400=initial.indices 2004 :=
      (initial_values initial).2.2.2.2.2.2.2.2.2.2.2.2.2
    have same:=memI x (by simpa only [pointer] using hx)
    exact same.trans (congrFun (run_memory initialAssignments initial) x)
  · intro i hi
    change out.indices i=initial.indices i
    exact (ixI i (by omega) (by omega) (by omega)).trans
      (assignments_large_frame initial initialAssignments (by simp) i hi)
  · intro i hi
    change out.registers i=initial.registers i
    rw [regI i (by omega)]
    change (initialRealResult {ready with pc:=0}).registers i=initial.registers i
    simpa [initialRealResult,ready,show i ≠ 64 by omega,show i ≠ 65 by omega] using
      congrFun (run_reals initialAssignments initial) i

def baseWeightResult (s : MachineState) : MachineState :=
  {s with pc:=2,registers:=Function.update (Function.update s.registers 32 (s.registers 48)) 33 (s.registers 49)}

def baseWeightProgram : Program := sequence baseWeightSetup
  NLAPolynomialFullGcdWeightProgram.globalProductProgram

theorem baseWeightSetup_correct (s : MachineState) (hpc : s.pc=0) :
    execute baseWeightSetup 2 s=some (baseWeightResult s) ∧ Halted baseWeightSetup (baseWeightResult s) := by
  constructor
  · simp [execute,step,baseWeightSetup,baseWeightResult,hpc]
  · rfl

theorem baseWeightProgram_correct (initial : MachineState) (hpc : initial.pc=0) :
    ∃ final,execute baseWeightProgram 10 initial=some final ∧ Halted baseWeightProgram final ∧
      word final 64 65=word initial 64 65*word initial 48 49 ∧
      final.memory=initial.memory ∧ final.indices=initial.indices ∧
      (∀ i : ℕ, 70  ≤  i  →  final.registers i=initial.registers i) := by
  let ready:=baseWeightResult initial
  have first:=baseWeightSetup_correct initial hpc
  have second:=NLAPolynomialFullGcdWeightProgram.globalProductProgram_correct {ready with pc:=0} rfl
  have all:=sequence_execute baseWeightSetup NLAPolynomialFullGcdWeightProgram.globalProductProgram
    2 7 initial ready _ first.1 first.2 second.1 second.2
  refine ⟨_,all.1,all.2,?_,rfl,rfl,?_⟩
  · have h:=NLAPolynomialFullGcdWeightProgram.globalProduct_value {ready with pc:=0}
    change word (NLAPolynomialFullGcdWeightProgram.globalProductResult {ready with pc:=0}) 64 65=_
    simpa [ready,baseWeightResult,word] using h
  · intro i hi
    change (NLAPolynomialFullGcdWeightProgram.globalProductResult {ready with pc:=0}).registers i=_
    rw [NLAPolynomialFullGcdWeightProgram.globalProduct_frame _ i hi]
    simp [ready,baseWeightResult,show i ≠ 32 by omega,show i ≠ 33 by omega]

end NLAPolynomialFullGcdOuterInitial
end
