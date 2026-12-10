module

public import SpectralRegularisation.Implementation.RootPositiveSquareBisectionWork

@[expose] public section

/-! Ordinary fourteen-entry square-comparison bisection code.
The trace-proof style is reused with attribution from the checked
NLAOrdinaryComplexDotProgram traces (Full's Dot18/Rect74); no proof credit is
recounted for that imported core or template. The code has no root opcode. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPositiveSquareBisectionProgram
open DeterministicSpectralRegularisation NLARootPositiveSquareBisection

def bisectionProgram : Program := [
  .indexLiteral 1 0 1,
  .literal 1 0 2,
  .literal 2 2 3,
  .literal 3 (1/2) 4,
  .indexLiteral 2 1 5,
  .indexBranchLT 1 0 6 13,
  .add 4 1 2 7,
  .mul 4 4 3 8,
  .mul 5 4 4 9,
  .branchLT 5 0 10 11,
  .copy 1 4 12,
  .copy 2 4 12,
  .indexAdd 1 1 2 5,
  .halt]

def initialized (s : MachineState) : MachineState :=
  {s with pc:=5, registers:=(Function.update (Function.update (Function.update s.registers 1 0) 2 2) 3 (1/2)), indices:=(Function.update (Function.update s.indices 1 0) 2 1)}

def bodyResult (s : MachineState) : MachineState :=
  let mid:=NLARootPositiveSquareBisection.midpoint (s.registers 1) (s.registers 2)
  let computed:=Function.update (Function.update s.registers 4 mid) 5 (mid^2)
  let changed:=if mid^2< s.registers 0 then Function.update computed 1 mid
    else Function.update computed 2 mid
  {s with pc:=5,registers:=changed,indices:=Function.update s.indices 1 (s.indices 1+1)}

theorem program_length : bisectionProgram.length=14 := rfl

theorem halt_fetch : bisectionProgram[13]?=some .halt := rfl

theorem initialize_execute (s : MachineState) (hpc : s.pc=0) :
    execute bisectionProgram 5 s=some (initialized s) := by
  simp [execute,step,bisectionProgram,initialized,hpc]

theorem body_execute (s : MachineState) (hpc : s.pc=5)
    (hlt : s.indices 1< s.indices 0)
    (hOne : s.indices 2=1) (hHalf : s.registers 3=1/2) :
    execute bisectionProgram 7 s=some (bodyResult s) := by
  by_cases h : (NLARootPositiveSquareBisection.midpoint (s.registers 1) (s.registers 2))^2< s.registers 0
  <;> simp only [NLARootPositiveSquareBisection.midpoint,pow_two,div_eq_mul_inv] at h
  <;> simp [execute,step,bisectionProgram,bodyResult,NLARootPositiveSquareBisection.midpoint,hpc,hlt,hOne,hHalf,
    pow_two,div_eq_mul_inv,h]

theorem finish_execute (s : MachineState) (hpc : s.pc=5)
    (hge : s.indices 0≤ s.indices 1) :
    execute bisectionProgram 1 s=some {s with pc:=13} := by
  simp [execute,step,bisectionProgram,hpc,Nat.not_lt.mpr hge]

theorem body_memory (s : MachineState) : (bodyResult s).memory=s.memory := rfl

theorem body_indices_high (s : MachineState) (i : ℕ) (hi : 3≤ i) :
    (bodyResult s).indices i=s.indices i := by
  simp [bodyResult,show i≠1 by omega]

theorem body_registers_high (s : MachineState) (i : ℕ) (hi : 6≤ i) :
    (bodyResult s).registers i=s.registers i := by
  by_cases h : (NLARootPositiveSquareBisection.midpoint (s.registers 1) (s.registers 2))^2 < s.registers 0
  <;> simp [bodyResult,h,show i≠1 by omega,show i≠2 by omega,
    show i≠4 by omega,show i≠5 by omega]

end NLARootPositiveSquareBisectionProgram
end
