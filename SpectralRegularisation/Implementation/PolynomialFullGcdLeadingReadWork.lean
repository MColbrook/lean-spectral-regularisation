module

public import SpectralRegularisation.Implementation.PolynomialFullGcdEuclideanProgramWork

@[expose] public section

/-! Charged leading-coefficient readback from the actual C/D arrays.
No hidden leading-register postcondition of the frozen half-round is used. -/
noncomputable section
namespace NLAPolynomialFullGcdLeadingRead
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAResultantScalarFactorMachine (word)

def addressAssignments : List Assignment := [
  .literal 13010 0,.literal 13011 1,.literal 13014 2,
  .sub 13012 13000 13011,.mul 13012 13012 13014,.add 13012 13002 13012,
  .sub 13013 13001 13011,.mul 13013 13013 13014,.add 13013 13003 13013]

def readProgram : Program := [
  .read 34 13012 1,.indexAdd 13012 13012 13011 2,.read 35 13012 3,
  .read 38 13013 4,.indexAdd 13013 13013 13011 5,.read 39 13013 6,.halt]

def readResult (s : MachineState) : MachineState :=
  {s with
    pc:=6
    indices:=Function.update (Function.update s.indices 13012 (s.indices 13012+1))
      13013 (s.indices 13013+1)
    registers:=Function.update (Function.update (Function.update (Function.update
      s.registers 34 (s.memory (s.indices 13012))) 35 (s.memory (s.indices 13012+1)))
      38 (s.memory (s.indices 13013))) 39 (s.memory (s.indices 13013+1))}

def leadingProgram : Program := sequence (program addressAssignments) readProgram

theorem address_values (s : MachineState) (n m cbase dbase : ℕ)
    (hN : s.indices 13000=n+1) (hM : s.indices 13001=m+1)
    (hC : s.indices 13002=cbase) (hD : s.indices 13003=dbase) :
    let ready:=run addressAssignments s
    ready.indices 13011=1 ∧ ready.indices 13012=cbase+2*n ∧ ready.indices 13013=dbase+2*m := by
  simp [addressAssignments,run,applyAssignment,value,destination,hN,hM,hC,hD,Nat.mul_comm]

theorem readProgram_correct (s : MachineState) (hpc : s.pc=0) (hOne : s.indices 13011=1) :
    execute readProgram 6 s=some (readResult s) ∧ Halted readProgram (readResult s) := by
  constructor
  · simp [execute,step,readProgram,readResult,hpc,hOne]
  · rfl

theorem read_values (s : MachineState) :
    word (readResult s) 34 35=readComplex s.memory (s.indices 13012) 0 ∧
      word (readResult s) 38 39=readComplex s.memory (s.indices 13013) 0 := by
  simp [word,readResult,readComplex]

theorem leadingProgram_correct (C D : Polynomial ℂ) (cbase dbase : ℕ)
    (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 13000=C.natDegree+1) (hM : initial.indices 13001=D.natDegree+1)
    (hC : initial.indices 13002=cbase) (hD : initial.indices 13003=dbase)
    (hCW : ∀ i < C.natDegree+1,readComplex initial.memory cbase i=C.coeff i)
    (hDW : ∀ i < D.natDegree+1,readComplex initial.memory dbase i=D.coeff i) :
    ∃ final,execute leadingProgram 16 initial=some final ∧ Halted leadingProgram final ∧
      word final 34 35=C.leadingCoeff ∧ word final 38 39=D.leadingCoeff ∧
      final.memory=initial.memory ∧
      (∀ i,i < 13010 ∨ 13014 < i → final.indices i=initial.indices i) ∧
      (∀ i,40 ≤ i → final.registers i=initial.registers i) := by
  let ready:=run addressAssignments initial
  obtain ⟨oneR,cR,dR⟩:=address_values initial C.natDegree D.natDegree cbase dbase hN hM hC hD
  let result:=readResult {ready with pc:=0}
  obtain ⟨er,hr⟩:=readProgram_correct {ready with pc:=0} rfl oneR
  obtain ⟨en,hn,_⟩:=program_correct addressAssignments initial hpc
  have all:=sequence_execute (program addressAssignments) readProgram 9 6 initial ready result en hn er hr
  refine ⟨_,all.1,all.2,?_,?_,?_,?_,?_⟩
  · change word result 34 35=C.leadingCoeff
    rw [(read_values {ready with pc:=0}).1]
    change readComplex ready.memory (ready.indices 13012) 0=C.leadingCoeff
    rw [cR,show ready.memory=initial.memory from run_memory _ _]
    simpa only [readComplex,Nat.mul_zero,Nat.add_zero,Polynomial.coeff_natDegree] using
      hCW C.natDegree (by omega)
  · change word result 38 39=D.leadingCoeff
    rw [(read_values {ready with pc:=0}).2]
    change readComplex ready.memory (ready.indices 13013) 0=D.leadingCoeff
    rw [dR,show ready.memory=initial.memory from run_memory _ _]
    simpa only [readComplex,Nat.mul_zero,Nat.add_zero,Polynomial.coeff_natDegree] using
      hDW D.natDegree (by omega)
  · change result.memory=initial.memory
    exact run_memory _ _
  · intro i hi
    change result.indices i=initial.indices i
    have outside : (run addressAssignments initial).indices i=initial.indices i := by
      apply run_index_outside
      simp [addressAssignments,destination]
      omega
    simpa [result,readResult,show i ≠ 13012 by omega,show i ≠ 13013 by omega] using outside
  · intro i hi
    change result.registers i=initial.registers i
    simp only [result,readResult]
    simp [show i ≠ 34 by omega,show i ≠ 35 by omega,show i ≠ 38 by omega,show i ≠ 39 by omega]
    exact congrFun (run_reals addressAssignments initial) i

end NLAPolynomialFullGcdLeadingRead
end
