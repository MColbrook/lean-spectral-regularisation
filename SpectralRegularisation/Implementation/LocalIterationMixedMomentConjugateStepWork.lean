module

public import SpectralRegularisation.Implementation.MatrixConjugateTransposeWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentLoopCodeWork

@[expose] public section

/-! One coefficient is actually conjugated by the existing ordinary
wordwise transpose/conjugation kernel at dimension1. It uses two output
words and preserves every high metadata register outside three setters. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentConjugateStep
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAUniformMatrixScheduler NLAMatrixMemoryRefinement

def assignments : List Assignment := [
  .mul 116071 116070 116092,.add 116072 116061 116071,.add 116073 116062 116071,
  .literal 0 1,.add 16 116072 116090,.add 17 116073 116090]

def sources : List Program := [NLANaturalIndexCode.program assignments,NLAMatrixConjugateTranspose.transposeProgram]
def size : ℕ := (sources.map List.length).sum
def stepProgram : Program := chainCode sources 0 size++[.halt]

structure Inputs (source output j : ℕ) (t : MachineState) : Prop where
  source : t.indices 116061=source
  output : t.indices 116062=output
  counter : t.indices 116070=j
  zero : t.indices 116090=0
  one : t.indices 116091=1
  two : t.indices 116092=2

structure Result (source output j : ℕ) (initial final : MachineState) : Prop where
  word : readComplex final.memory output j=star (readComplex initial.memory source j)
  memory : ∀ a : ℕ,(a < output+2*j ∨ output+2*j+2 ≤ a) → final.memory a=initial.memory a
  indices : ∀ i,47200 ≤ i → (i<116071 ∨ 116074 ≤ i) → final.indices i=initial.indices i
  registers : ∀ i,83 ≤ i → final.registers i=initial.registers i

theorem assignment_values (source output j : ℕ) (t : MachineState) (h : Inputs source output j t) :
    (run assignments t).indices 0=1 ∧ (run assignments t).indices 16=source+2*j ∧
      (run assignments t).indices 17=output+2*j := by
  simp [assignments,run,applyAssignment,destination,NLANaturalIndexCode.value,
    h.source,h.output,h.counter,h.zero,h.two,Nat.mul_comm]

theorem assignment_indices (t : MachineState) (i : ℕ) (hi : 47200 ≤ i)
    (ho : i<116071 ∨ 116074 ≤ i) : (run assignments t).indices i=t.indices i := by
  apply run_index_outside
  simp [assignments,destination]
  omega

theorem step_halted (t : MachineState) (hp : t.pc=size) : Halted stepProgram t := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,stepProgram,hp,size] using h

theorem step_correct (source output j : ℕ) (initial : MachineState) (hp : initial.pc=0)
    (h : Inputs source output j initial) (hs : source+2*j+2 ≤ output+2*j) :
    ∃ final,execute stepProgram 35 initial=some final ∧ Halted stepProgram final ∧
      final.pc=size ∧ Result source output j initial final := by
  let ready:=run assignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct assignments {initial with pc:=0} rfl
  have h0 : Inputs source output j {initial with pc:=0}:=by exact {h with}
  obtain ⟨hN,hS,hO⟩:=assignment_values source output j {initial with pc:=0} h0
  obtain ⟨raw,heK,hhK,_,hWords,hm,hi,hr⟩:=NLAMatrixConjugateTranspose.transposeProgram_correct
    1 (source+2*j) (output+2*j) {ready with pc:=0} rfl hN hS hO (Or.inl (by simpa using hs))
  have hReadyM : ready.memory=initial.memory:=run_memory _ _
  have hWord : readComplex raw.memory output j=star (readComplex initial.memory source j) := by
    have hCell:=congrFun (congrFun hWords (0:Fin 1)) (0:Fin 1)
    change readComplex raw.memory (output+2*j) 0=star (readComplex ready.memory (source+2*j) 0) at hCell
    rw [hReadyM] at hCell
    simpa only [readComplex,Nat.mul_zero,Nat.add_zero] using hCell
  have hTrace : ChainExecution sources initial 35 raw :=
    .cons _ _ initial ready raw 6 _ heA hhA (.cons _ [] ready raw raw 27 0 heK hhK (.nil raw))
  have he:=NLARootChargedChainEndpoint.chain_executes sources size
    (by change (NLANaturalIndexCode.program assignments :: _)≠[];intro h;cases h) initial raw 35 hp hTrace
  refine ⟨{raw with pc:=size},he,step_halted _ rfl,rfl,hWord,?_,?_,?_⟩
  · intro a ha
    exact (hm a (by simpa only [Nat.mul_one] using ha)).trans (congrFun hReadyM a)
  · intro i hLow hOut
    exact (hi i (by omega) (by omega)).trans (assignment_indices {initial with pc:=0} i hLow hOut)
  · intro i hLow
    exact (hr i (by omega)).trans (congrFun (run_reals assignments {initial with pc:=0}) i)

end NLALocalIterationMixedMomentConjugateStep
end
