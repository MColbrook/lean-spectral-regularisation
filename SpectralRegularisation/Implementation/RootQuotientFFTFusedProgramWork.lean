module

public import SpectralRegularisation.Implementation.RootQuotientFFTSignedRotationWork

@[expose] public section

/-! Fixed ordinary RAM code for u plus/minus a signed rotation of v.
This module defines the literal program and its contract. The execution
proof is a separate module; program-length facts are not semantic proof. -/
noncomputable section
set_option autoImplicit false
namespace NLARootQuotientFFTFusedButterfly
open DeterministicSpectralRegularisation NLARootQuotientFFTSignedRotation

def complexAt (memory : ℕ→ℝ) (base j : ℕ) : ℂ :=
  ⟨memory (base+2*j),memory (base+2*j+1)⟩

def disjointSpan (D A B : ℕ) : Prop := A+2*D ≤ B ∨ B+2*D ≤ A

def program : Program := [
  .indexLiteral 62007 1 1,
  .indexLiteral 62008 2 2,
  .indexLiteral 62006 0 3,
  .literal 9 0 4,
  .indexBranchLT 62006 62000 5 38,
  .indexBranchLT 62006 62001 6 9,
  .indexAdd 62009 62006 62000 7,
  .indexSub 62009 62009 62001 8,
  .copy 0 0 11,
  .indexSub 62009 62006 62001 10,
  .copy 0 0 11,
  .indexMul 62010 62006 62008 12,
  .indexAdd 62011 62002 62010 13,
  .indexAdd 62013 62004 62010 14,
  .indexAdd 62014 62005 62010 15,
  .indexMul 62012 62009 62008 16,
  .indexAdd 62012 62003 62012 17,
  .read 0 62011 18,
  .indexAdd 62011 62011 62007 19,
  .read 1 62011 20,
  .read 2 62012 21,
  .indexAdd 62012 62012 62007 22,
  .read 3 62012 23,
  .indexBranchLT 62006 62001 24 26,
  .sub 2 9 2 25,
  .sub 3 9 3 26,
  .add 4 0 2 27,
  .add 5 1 3 28,
  .sub 6 0 2 29,
  .sub 7 1 3 30,
  .write 62013 4 31,
  .indexAdd 62013 62013 62007 32,
  .write 62013 5 33,
  .write 62014 6 34,
  .indexAdd 62014 62014 62007 35,
  .write 62014 7 36,
  .indexAdd 62006 62006 62007 37,
  .copy 0 0 4,
  .halt]

structure InputData (D shift A B C E : ℕ) (s : MachineState) : Prop where
  count : s.indices 62000=D
  shiftWord : s.indices 62001=shift
  left : s.indices 62002=A
  right : s.indices 62003=B
  plus : s.indices 62004=C
  minus : s.indices 62005=E
  shiftBound : shift ≤ D
  ac : disjointSpan D A C
  ae : disjointSpan D A E
  bc : disjointSpan D B C
  be : disjointSpan D B E
  ce : disjointSpan D C E

structure Result (D shift A B C E : ℕ) (s f : MachineState) : Prop where
  inputs : InputData D shift A B C E f
  counter : f.indices 62006=D
  plus : ∀j < D,complexAt f.memory C j=complexAt s.memory A j+rotate D shift (complexAt s.memory B) j
  minus : ∀j < D,complexAt f.memory E j=complexAt s.memory A j-rotate D shift (complexAt s.memory B) j
  memoryFrame : ∀x,(x < C ∨ C+2*D ≤ x) → (x < E ∨ E+2*D ≤ x) → f.memory x=s.memory x
  indexFrame : ∀i,i < 62006 ∨ 62015 ≤ i → f.indices i=s.indices i
  realFrame : ∀r,10 ≤ r → f.registers r=s.registers r

theorem program_length : program.length=39 := rfl

theorem program_header : program[4]?=some (.indexBranchLT 62006 62000 5 38) := rfl

theorem program_halt : program[38]?=some .halt := rfl

end NLARootQuotientFFTFusedButterfly
end
