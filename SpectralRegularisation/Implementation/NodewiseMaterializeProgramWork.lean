module

public import SpectralRegularisation.Implementation.NodewiseQuotientWork

@[expose] public section

noncomputable section
namespace NLANodewiseMaterializeProgram
open DeterministicSpectralRegularisation NLANodewiseQuotient

/-- Runtime0=n; ordinary numerator/nodeA/nodeB/output bases20/21/22/23.
The fixed code derives both indices and all cell addresses. -/
def entryCode : Program := [
  .indexLiteral 1 1 1,.indexLiteral 4 0 2,.indexLiteral 7 2 3,
  .indexBranchLT 4 0 4 43,.indexLiteral 5 0 5,.indexBranchLT 5 0 6 42,
  .indexMul 15 4 0 7,.indexAdd 15 15 5 8,.indexMul 15 15 7 9,
  .indexAdd 18 23 15 10,.indexAdd 15 20 15 11,
  .indexMul 16 4 7 12,.indexAdd 16 21 16 13,
  .indexMul 17 5 7 14,.indexAdd 17 22 17 15]

def suffix : Program := [.indexAdd 4 4 1 3,.halt]

def materializeProgram : Program :=
  embedProgram entryCode quotientProgram suffix (.indexAdd 5 5 1 5)

theorem prefix_length : entryCode.length = 15 := rfl
theorem materializeProgram_length : materializeProgram.length = 44 := rfl

def ready (s : MachineState) : MachineState :=
  {s with pc := 3,indices := Function.update (Function.update (Function.update s.indices 1 1) 4 0) 7 2}

def addressed (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 15 (s.indices 4*s.indices 0)
  let ix := Function.update ix 15 (s.indices 4*s.indices 0+s.indices 5)
  let ix := Function.update ix 15 ((s.indices 4*s.indices 0+s.indices 5)*s.indices 7)
  let ix := Function.update ix 18 (s.indices 23+(s.indices 4*s.indices 0+s.indices 5)*s.indices 7)
  let ix := Function.update ix 15 (s.indices 20+(s.indices 4*s.indices 0+s.indices 5)*s.indices 7)
  let ix := Function.update ix 16 (s.indices 4*s.indices 7)
  let ix := Function.update ix 16 (s.indices 21+s.indices 4*s.indices 7)
  let ix := Function.update ix 17 (s.indices 5*s.indices 7)
  {s with pc := 15,indices := Function.update ix 17 (s.indices 22+s.indices 5*s.indices 7)}

def bodyResult (s : MachineState) : MachineState :=
  relocateState 15 (result {addressed s with pc := 0})

def advanceColumn (s : MachineState) : MachineState :=
  {s with pc := 5,indices := Function.update s.indices 5 (s.indices 5+s.indices 1)}

def resetColumn (s : MachineState) : MachineState :=
  {s with pc := 5,indices := Function.update s.indices 5 0}

def advanceRow (s : MachineState) : MachineState :=
  {s with pc := 3,indices := Function.update s.indices 4 (s.indices 4+s.indices 1)}

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute materializeProgram 3 s = some (ready s) := by
  simp [execute,step,materializeProgram,embedProgram,entryCode,suffix,quotientProgram,hpc,ready]

theorem addressed_execute (s : MachineState) (hpc : s.pc = 6) :
    execute materializeProgram 9 s = some (addressed s) := by
  simp [execute,step,materializeProgram,embedProgram,entryCode,suffix,quotientProgram,hpc,addressed]

theorem body_execute (s : MachineState) (hpc : s.pc = 6)
    (hApart : complexWord s.memory (s.indices 21+s.indices 4*s.indices 7) ≠
      complexWord s.memory (s.indices 22+s.indices 5*s.indices 7)) :
    execute materializeProgram 35 s = some (bodyResult s) := by
  have he := result_execute {addressed s with pc := 0} rfl (by
    simpa [addressed] using hApart)
  have hStart : relocateState entryCode.length {addressed s with pc := 0} = addressed s := rfl
  have hc := embedProgram_execute entryCode quotientProgram suffix (.indexAdd 5 5 1 5)
    26 {addressed s with pc := 0} (result {addressed s with pc := 0}) he
  rw [hStart] at hc
  rw [show 35 = 9+26 by decide,execute_add,addressed_execute s hpc,Option.bind_some]
  exact hc

theorem body_pc (s : MachineState) : (bodyResult s).pc = 41 := rfl

theorem body_indices (s : MachineState) (i : ℕ)
    (hi : i ≠ 1 ∧ i ≠ 3 ∧ i ≠ 15 ∧ i ≠ 16 ∧ i ≠ 17 ∧ i ≠ 18) :
    (bodyResult s).indices i = s.indices i := by
  simp [bodyResult,relocateState,result,stored,divided,difference,loaded,addressed,
    hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,hi.2.2.2.2.2]

theorem body_one (s : MachineState) : (bodyResult s).indices 1 = 1 := by
  simp [bodyResult,relocateState,result,stored,divided,difference,loaded,addressed]

theorem body_registers (s : MachineState) (i : ℕ) (hi : 10 ≤ i) :
    (bodyResult s).registers i = s.registers i := by
  simp [bodyResult,relocateState,result,stored,divided,difference,loaded,addressed,
    Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : i ≠ 1),
    Function.update_of_ne (by omega : i ≠ 2),Function.update_of_ne (by omega : i ≠ 3),
    Function.update_of_ne (by omega : i ≠ 4),Function.update_of_ne (by omega : i ≠ 5),
    Function.update_of_ne (by omega : i ≠ 6),Function.update_of_ne (by omega : i ≠ 7),
    Function.update_of_ne (by omega : i ≠ 8),Function.update_of_ne (by omega : i ≠ 9)]

theorem body_with_pc (s : MachineState) (pc : ℕ) : bodyResult {s with pc := pc} = bodyResult s := rfl

theorem body_memory (s : MachineState) (hTwo : s.indices 7 = 2) :
    (bodyResult s).memory =
      let z := complexWord s.memory (s.indices 20+2*(s.indices 4*s.indices 0+s.indices 5))
      let a := complexWord s.memory (s.indices 21+2*s.indices 4)
      let b := complexWord s.memory (s.indices 22+2*s.indices 5)
      Function.update (Function.update s.memory
        (s.indices 23+2*(s.indices 4*s.indices 0+s.indices 5)) (z/(a-b)).re)
        (s.indices 23+2*(s.indices 4*s.indices 0+s.indices 5)+1) (z/(a-b)).im := by
  simp [bodyResult,relocateState,result,stored,divided,difference,loaded,addressed,
    hTwo,complexWord,Complex.div_re,Complex.div_im,Complex.normSq_apply,Nat.mul_comm,add_div,sub_div]

end NLANodewiseMaterializeProgram

