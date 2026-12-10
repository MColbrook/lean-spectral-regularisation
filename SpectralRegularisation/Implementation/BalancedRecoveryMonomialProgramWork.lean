module

public import SpectralRegularisation.Implementation.ZeroWordArrayWork
public import SpectralRegularisation.Implementation.RootCirclePreparationProgramWork

@[expose] public section

/-! Fixed ordinary k/fresh-arena to all k+1 complex words of X^k.
The zeroing loop is charged in real words, including both coordinates. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryMonomialProgram
open Polynomial DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAPolynomialDegree

def setupAssignments : List Assignment := [
  .literal 32013 0,.literal 32014 1,.literal 32015 2,
  .add 32045 32003 32013,.add 32046 32009 32014,.mul 0 32046 32015,
  .add 16 32045 32013,.mul 32049 32009 32015,.add 32049 32045 32049]

def markProgram : Program := [.literal 0 1 1,.write 32049 0 2,.halt]

def marked (s : MachineState) : MachineState :=
  {s with
    pc := 2
    registers := (Function.update s.registers 0 1)
    memory := (Function.update s.memory (s.indices 32049) 1)}

def finishAssignments : List Assignment := [
  .add 0 32046 32013,.add 16 32045 32013,.mul 32049 32046 32015,
  .add 17 32045 32049,.add 32003 17 32013]

def sources : List Program := [program setupAssignments,NLAZeroWordArray.zeroProgram,markProgram,program finishAssignments]
def size : ℕ := (sources.map List.length).sum
def monomialProgram : Program := chainCode sources 0 size++[.halt]
def privateIndices : List ℕ := [0,16,17,32003,32013,32014,32015,32045,32046,32049]

theorem setup_values (k B : ℕ) (s : MachineState) (hk : s.indices 32009=k) (hB : s.indices 32003=B) :
    let t:=run setupAssignments {s with pc:=0}
    t.indices 0=2*(k+1) ∧ t.indices 16=B ∧ t.indices 32049=B+2*k ∧
      t.indices 32045=B ∧ t.indices 32046=k+1 ∧ t.indices 32013=0 ∧ t.indices 32015=2 ∧
      t.memory=s.memory ∧ t.registers=s.registers := by
  simp [setupAssignments,run,applyAssignment,destination,value,hk,hB,Nat.mul_comm]

theorem finish_values (k B : ℕ) (s : MachineState)
    (hB : s.indices 32045=B) (hK : s.indices 32046=k+1)
    (hz : s.indices 32013=0) (ht : s.indices 32015=2) :
    let t:=run finishAssignments {s with pc:=0}
    t.indices 0=k+1 ∧ t.indices 16=B ∧ t.indices 17=B+2*(k+1) ∧
      t.indices 32003=B+2*(k+1) ∧ t.memory=s.memory ∧ t.registers=s.registers := by
  simp [finishAssignments,run,applyAssignment,destination,value,hB,hK,hz,ht,Nat.mul_comm]

theorem assignment_frame (args : List Assignment) (hArgs : args=setupAssignments ∨ args=finishAssignments)
    (s : MachineState) (i : ℕ) (hi : i∉privateIndices) : (run args s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  rcases hArgs with rfl|rfl
  · simp [setupAssignments] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [privateIndices,destination]
  · simp [finishAssignments] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp_all [privateIndices,destination]

theorem mark_execute (s : MachineState) (hpc : s.pc=0) :
    execute markProgram 2 s=some (marked s) ∧ Halted markProgram (marked s) ∧
      (marked s).indices=s.indices ∧ (∀ i,1 ≤ i → (marked s).registers i=s.registers i) := by
  refine ⟨?_,?_,rfl,?_⟩
  · simp [execute,step,markProgram,marked,hpc]
  · simp [Halted,markProgram,marked]
  · intro i hi
    have hn : i≠0 := by omega
    simp [marked,hn]

theorem mark_words (k B : ℕ) (s : MachineState) (hPtr : s.indices 32049=B+2*k)
    (hZero : ∀ j<2*(k+1),s.memory (B+j)=0) :
    ∀ i<k+1,readComplex (marked s).memory B i=(X^k:ℂ[X]).coeff i := by
  intro i hi
  have him : B+2*i+1≠B+2*k := by omega
  have him' : B+(2*i+1)≠B+2*k := by omega
  have hzR:=hZero (2*i) (by omega)
  have hzI:=hZero (2*i+1) (by omega)
  by_cases hik : i=k
  · subst i
    apply Complex.ext <;> simp [readComplex,marked,Function.update,hPtr,him,him',hzR,hzI,Nat.add_assoc]
  · have hre : B+2*i≠B+2*k := by omega
    apply Complex.ext <;> simp [readComplex,marked,Function.update,hPtr,him,him',hre,hzR,hzI,hik,Ne.symm hik,Nat.add_assoc] <;> omega

theorem monomial_halted (s : MachineState) (hpc : s.pc=size) : Halted monomialProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,monomialProgram,hpc,size] using h

theorem monomial_trace_executes (s t : MachineState) (ticks : ℕ)
    (h : ChainExecution sources s ticks t) :
    execute monomialProgram ticks {s with pc:=0}=some {t with pc:=size} := by
  have he:=chainExecution_compile h [] [.halt] size
  simpa [monomialProgram,sources] using he

end NLABalancedRecoveryMonomialProgram
end
