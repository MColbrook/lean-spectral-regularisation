module

public import SpectralRegularisation.Implementation.RootRealDyadicCountMathWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
namespace NLARootBatch.ReferencePrecisionMachine
open DeterministicSpectralRegularisation

/-- Input index 0 is n, 91010 is L, 114012 points to the physical weights
and 31 is the first fresh address. The program writes the sorter's three
fields in the order negative dyadic level, original label, positive bits. -/
def program : Program := [
  .indexLiteral 171000 0 1,.indexLiteral 171001 1 2,
  .indexLiteral 171004 32 3,.indexMul 171004 171004 91010 4,
  .indexLiteral 171005 128 5,.indexAdd 171004 171004 171005 6,
  .indexToReal 171000 171004 7,.indexAdd 171002 31 171000 8,
  .indexBranchLT 171000 0 9 26,.indexAdd 171003 114012 171000 10,
  .read 171001 171003 11,.add 171001 171000 171001 12,
  .literal 171004 1 13,.literal 171002 1 14,.literal 171003 0 15,
  .branchLT 171002 171001 16 18,.add 171002 171002 171002 17,
  .sub 171003 171003 171004 15,.write 171002 171003 19,
  .indexAdd 171002 171002 171001 20,.indexToReal 171005 171000 21,
  .write 171002 171005 22,.indexAdd 171002 171002 171001 23,
  .write 171002 171002 24,.indexAdd 171002 171002 171001 25,
  .indexAdd 171000 171000 171001 8,.indexLiteral 171004 0 27,
  .indexAdd 114310 0 171004 28,.indexAdd 114311 31 171004 29,
  .indexAdd 114312 171002 171004 30,.indexLiteral 171004 3 31,
  .indexMul 171004 171004 0 32,.indexAdd 31 171002 171004 33,.halt]

def entered (s : MachineState) : MachineState :=
  let a := s.indices 114012 + s.indices 171000
  let target := s.registers 171000 + s.memory a
  {s with
    indices := Function.update s.indices 171003 a
    registers := Function.update (Function.update s.registers 171001 target) 171004 1}

def probe (s : MachineState) (pc k : ℕ) : MachineState :=
  {s with pc := pc, registers := Function.update (Function.update s.registers
    171002 ((2:ℝ)^k)) 171003 (-(k:ℝ))}

theorem begin_row (s : MachineState) (pc : s.pc=8) (next : s.indices 171000 < s.indices 0) :
    execute program 7 s = some (probe (entered s) 15 0) := by
  simp [execute,step,program,pc,next,probe,entered,Function.update_apply]

theorem grow (s : MachineState) (k : ℕ) (one : s.registers 171004=1)
    (more : (2:ℝ)^k < s.registers 171001) :
    execute program 3 (probe s 15 k) = some (probe s 15 (k+1)) := by
  simp [execute,step,program,probe,one,more,Function.update_apply,pow_succ,Nat.cast_succ]
  funext i
  by_cases a : i=171002 <;> by_cases b : i=171003 <;> simp [Function.update_apply,a,b] <;> ring

theorem done_probe (s : MachineState) (k : ℕ) (done : s.registers 171001 ≤ (2:ℝ)^k) :
    execute program 1 (probe s 15 k) = some (probe s 18 k) := by
  simp [execute,step,program,probe,not_lt.mpr done,Function.update_apply]

theorem loop (s : MachineState) (one : s.registers 171004=1)
    (k remaining : ℕ) (total : k+remaining=NLARootRealDyadicCount.ceiling (s.registers 171001)) :
    execute program (3*remaining+1) (probe s 15 k) =
      some (probe s 18 (NLARootRealDyadicCount.ceiling (s.registers 171001))) := by
  induction remaining generalizing k with
  | zero =>
    have eq : k=NLARootRealDyadicCount.ceiling (s.registers 171001) := by omega
    subst k
    simpa using done_probe s _ (NLARootRealDyadicCount.ceiling_spec _)
  | succ m ih =>
    have more := NLARootRealDyadicCount.ceiling_min (s.registers 171001) k (by omega)
    rw [show 3*(m+1)+1=3+(3*m+1) by omega,execute_add,grow s k one more,Option.bind_some]
    exact ih (k+1) (by omega)

end NLARootBatch.ReferencePrecisionMachine
end
