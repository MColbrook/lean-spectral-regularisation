module

public import SpectralRegularisation.Implementation.NodewiseQuotientWork

@[expose] public section

noncomputable section
namespace NLANodewiseCompletion
open DeterministicSpectralRegularisation NLANodewiseQuotient

/-- Actual complex equality uses two ordinary real comparisons. -/
def comparisonCode : Program := [
  .indexLiteral 1 1 1,.read 0 16 2,.read 1 17 3,.branchEQ 0 1 4 9,
  .indexAdd 3 16 1 5,.read 0 3 6,.indexAdd 3 17 1 7,.read 1 3 8,
  .branchEQ 0 1 36 9]

def diagonalCode : Program := [
  .read 0 19 37,.indexAdd 3 19 1 38,.read 1 3 39,
  .write 18 0 40,.indexAdd 3 18 1 41,.write 3 1 42,.halt]

/-- Input19 is the ordinary diagonal/fallback cell. Equal actual stored nodes
copy it; unequal nodes execute the guarded quotient primitive. -/
def completionProgram : Program :=
  embedProgram comparisonCode quotientProgram diagonalCode (.copy 0 0 42)

theorem completionProgram_length : completionProgram.length = 43 := rfl

def compared (s : MachineState) : MachineState :=
  let a := complexWord s.memory (s.indices 16)
  let b := complexWord s.memory (s.indices 17)
  if a.re = b.re then
    {s with
      pc := if a.im = b.im then 36 else 9
      indices := Function.update (Function.update s.indices 1 1) 3 (s.indices 17+1)
      registers := Function.update (Function.update s.registers 0 a.im) 1 b.im}
  else
    {s with
      pc := 9
      indices := Function.update s.indices 1 1
      registers := Function.update (Function.update s.registers 0 a.re) 1 b.re}

def realLoaded (s : MachineState) : MachineState :=
  {s with
    pc := 3
    indices := Function.update s.indices 1 1
    registers := Function.update (Function.update s.registers 0 (s.memory (s.indices 16)))
      1 (s.memory (s.indices 17))}

def imaginaryLoaded (s : MachineState) : MachineState :=
  {s with
    pc := 8
    indices := Function.update (Function.update s.indices 1 1) 3 (s.indices 17+1)
    registers := Function.update (Function.update s.registers 0 (s.memory (s.indices 16+1)))
      1 (s.memory (s.indices 17+1))}

theorem realLoaded_execute (s : MachineState) (hpc : s.pc = 0) :
    execute completionProgram 3 s = some (realLoaded s) := by
  simp [execute,step,completionProgram,embedProgram,comparisonCode,diagonalCode,
    quotientProgram,realLoaded,hpc]

theorem imaginaryLoaded_execute (s : MachineState) :
    execute completionProgram 4 {realLoaded s with pc := 4} = some (imaginaryLoaded s) := by
  simp [execute,step,completionProgram,embedProgram,comparisonCode,diagonalCode,
    quotientProgram,realLoaded,imaginaryLoaded]
  funext i
  by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp_all

theorem compared_execute (s : MachineState) (hpc : s.pc = 0) :
    ∃ ticks, execute completionProgram ticks s = some (compared s) ∧ ticks ≤ 9 := by
  by_cases hr : (complexWord s.memory (s.indices 16)).re = (complexWord s.memory (s.indices 17)).re
  · have hr' : s.memory (s.indices 16) = s.memory (s.indices 17) := hr
    have hBranch : execute completionProgram 1 (realLoaded s) = some {realLoaded s with pc := 4} := by
      simp [execute,step,completionProgram,embedProgram,comparisonCode,diagonalCode,
        quotientProgram,realLoaded,hr']
    have hLast : execute completionProgram 1 (imaginaryLoaded s) = some (compared s) := by
      simp only [compared,hr,ite_true]
      simp [execute,step,completionProgram,embedProgram,comparisonCode,diagonalCode,
        quotientProgram,imaginaryLoaded,complexWord]
      rfl
    refine ⟨9,?_,by decide⟩
    rw [show 9 = 3+(1+(4+1)) by decide,execute_add,realLoaded_execute s hpc,Option.bind_some,
      execute_add,hBranch,Option.bind_some,execute_add,imaginaryLoaded_execute s,Option.bind_some,hLast]
  · have hr' : s.memory (s.indices 16) ≠ s.memory (s.indices 17) := hr
    have hLast : execute completionProgram 1 (realLoaded s) = some (compared s) := by
      simp only [compared,hr,ite_false]
      simp [execute,step,completionProgram,embedProgram,comparisonCode,diagonalCode,
        quotientProgram,realLoaded,complexWord,hr']
    refine ⟨4,?_,by decide⟩
    rw [show 4 = 3+1 by decide,execute_add,realLoaded_execute s hpc,Option.bind_some,hLast]

theorem compared_pc (s : MachineState) :
    (compared s).pc = if complexWord s.memory (s.indices 16) = complexWord s.memory (s.indices 17)
      then 36 else 9 := by
  dsimp only [compared]
  split_ifs with hr hi heq heq
  all_goals simp_all [Complex.ext_iff]

theorem compared_memory (s : MachineState) : (compared s).memory = s.memory := by
  dsimp only [compared];split_ifs <;> rfl

theorem compared_indices (s : MachineState) (i : ℕ) (h1 : i ≠ 1) (h3 : i ≠ 3) :
    (compared s).indices i = s.indices i := by
  dsimp only [compared];split_ifs <;> simp [h1,h3]

theorem compared_one (s : MachineState) : (compared s).indices 1 = 1 := by
  dsimp only [compared];split_ifs <;> simp

theorem compared_registers (s : MachineState) (i : ℕ) (hi : 2 ≤ i) :
    (compared s).registers i = s.registers i := by
  dsimp only [compared];split_ifs <;> simp [show i ≠ 0 by omega,show i ≠ 1 by omega]

def copied (s : MachineState) : MachineState :=
  let z := complexWord s.memory (s.indices 19)
  {s with
    pc := 42
    indices := Function.update s.indices 3 (s.indices 18+1)
    registers := Function.update (Function.update s.registers 0 z.re) 1 z.im
    memory := Function.update (Function.update s.memory (s.indices 18) z.re) (s.indices 18+1) z.im}

theorem copied_execute (s : MachineState) (hpc : s.pc = 36) (hOne : s.indices 1 = 1) :
    execute completionProgram 6 s = some (copied s) := by
  simp [execute,step,completionProgram,embedProgram,comparisonCode,diagonalCode,
    quotientProgram,hpc,hOne,copied,complexWord]

def completedState (s : MachineState) : MachineState :=
  if complexWord s.memory (s.indices 16) = complexWord s.memory (s.indices 17)
  then copied (compared s)
  else {relocateState 9 (result {compared s with pc := 0}) with pc := 42}

theorem completionProgram_correct (s : MachineState) (hpc : s.pc = 0) :
    ∃ ticks final, execute completionProgram ticks s = some final ∧ ticks ≤ 36 ∧
      Halted completionProgram final ∧ final.pc = 42 ∧
      complexWord final.memory (s.indices 18) =
        (if complexWord s.memory (s.indices 16) = complexWord s.memory (s.indices 17)
        then complexWord s.memory (s.indices 19)
        else complexWord s.memory (s.indices 15) /
          (complexWord s.memory (s.indices 16)-complexWord s.memory (s.indices 17))) ∧
      (∀ a, a ≠ s.indices 18 → a ≠ s.indices 18+1 → final.memory a = s.memory a) ∧
      (∀ i, i ≠ 1 → i ≠ 3 → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) ∧ final = completedState s := by
  obtain ⟨tc,hec,htc⟩ := compared_execute s hpc
  have h18 : (compared s).indices 18 = s.indices 18 := compared_indices s 18 (by decide) (by decide)
  have h19 : (compared s).indices 19 = s.indices 19 := compared_indices s 19 (by decide) (by decide)
  by_cases hEq : complexWord s.memory (s.indices 16) = complexWord s.memory (s.indices 17)
  · have hpcC : (compared s).pc = 36 := by simp [compared_pc,hEq]
    have heCopy := copied_execute (compared s) hpcC (compared_one s)
    refine ⟨tc+6,copied (compared s),?_,by omega,rfl,rfl,?_,?_,?_,?_,?_⟩
    · rw [execute_add,hec,Option.bind_some];exact heCopy
    · rw [if_pos hEq]
      simp [copied,complexWord,compared_memory,h18,h19]
    · intro a h0 h1
      simp [copied,compared_memory,h18,Function.update_of_ne h0,Function.update_of_ne h1]
    · intro i h1 h3
      simpa [copied,h3] using compared_indices s i h1 h3
    · intro i hi
      simpa [copied,show i ≠ 0 by omega,show i ≠ 1 by omega] using compared_registers s i (by omega)
    · simp [completedState,hEq]
  · let source : MachineState := {compared s with pc := 0}
    have hApart : complexWord source.memory (source.indices 16) ≠
        complexWord source.memory (source.indices 17) := by
      simpa [source,compared_memory,compared_indices s 16 (by decide) (by decide),
        compared_indices s 17 (by decide) (by decide)] using hEq
    obtain ⟨out,he,hh,hp,hv,hm,hi,hr⟩ := quotientProgram_correct source rfl hApart
    have hOut : out = result source := by
      exact Option.some.inj (he.symm.trans (result_execute source rfl hApart))
    have hpcC : (compared s).pc = 9 := by simp [compared_pc,hEq]
    have hStart : relocateState comparisonCode.length source = compared s := by
      change {compared s with pc := 9+0} = compared s
      rw [Nat.add_zero,←hpcC]
    have heCall := embedProgram_execute comparisonCode quotientProgram diagonalCode (.copy 0 0 42)
      26 source out he
    rw [hStart] at heCall
    change execute completionProgram 26 (compared s) = some (relocateState 9 out) at heCall
    let final : MachineState := {relocateState 9 out with pc := 42}
    have hStop : execute completionProgram 1 (relocateState 9 out) = some final := by
      have hOutPC : (relocateState 9 out).pc = 35 := by simp [relocateState,hp]
      simp [execute,step,completionProgram,embedProgram,comparisonCode,diagonalCode,
        quotientProgram,relocateInstruction,hOutPC,final]
    refine ⟨tc+(26+1),final,?_,by omega,rfl,rfl,?_,?_,?_,?_,?_⟩
    · rw [execute_add,hec,Option.bind_some,execute_add,heCall,Option.bind_some];exact hStop
    · simpa [final,relocateState,source,compared_memory,hEq,
        compared_indices s 15 (by decide) (by decide),
        compared_indices s 16 (by decide) (by decide),
        compared_indices s 17 (by decide) (by decide),h18] using hv
    · intro a h0 h1
      simpa [final,relocateState,source,compared_memory] using hm a (by simpa [source,h18] using h0) (by simpa [source,h18] using h1)
    · intro i h1 h3
      exact (hi i h1 h3).trans (compared_indices s i h1 h3)
    · intro i h
      exact (hr i h).trans (compared_registers s i (by omega))
    · simp [final,completedState,hEq,hOut,source]

theorem completedState_pc (s : MachineState) : (completedState s).pc = 42 := by
  dsimp only [completedState]
  split_ifs <;> rfl

theorem completedState_indices (s : MachineState) (i : ℕ) (h1 : i ≠ 1) (h3 : i ≠ 3) :
    (completedState s).indices i = s.indices i := by
  dsimp only [completedState]
  split_ifs <;>
    simpa [copied,relocateState,result,stored,divided,difference,loaded,h1,h3] using
      compared_indices s i h1 h3

theorem completedState_registers (s : MachineState) (i : ℕ) (hi : 10 ≤ i) :
    (completedState s).registers i = s.registers i := by
  dsimp only [completedState]
  split_ifs <;>
    simpa [copied,relocateState,result,stored,divided,difference,loaded,
      Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : i ≠ 1),
      Function.update_of_ne (by omega : i ≠ 2),Function.update_of_ne (by omega : i ≠ 3),
      Function.update_of_ne (by omega : i ≠ 4),Function.update_of_ne (by omega : i ≠ 5),
      Function.update_of_ne (by omega : i ≠ 6),Function.update_of_ne (by omega : i ≠ 7),
      Function.update_of_ne (by omega : i ≠ 8),Function.update_of_ne (by omega : i ≠ 9)] using
      compared_registers s i (by omega)

theorem completedState_one (s : MachineState) : (completedState s).indices 1 = 1 := by
  dsimp only [completedState]
  split_ifs <;> simp [copied,relocateState,result,stored,divided,difference,loaded,compared_one]

theorem completedState_memory (s : MachineState) :
    (completedState s).memory =
      let z := if complexWord s.memory (s.indices 16) = complexWord s.memory (s.indices 17)
        then complexWord s.memory (s.indices 19)
        else complexWord s.memory (s.indices 15) /
          (complexWord s.memory (s.indices 16)-complexWord s.memory (s.indices 17))
      Function.update (Function.update s.memory (s.indices 18) z.re) (s.indices 18+1) z.im := by
  by_cases hEq : complexWord s.memory (s.indices 16) = complexWord s.memory (s.indices 17)
  all_goals
    simp only [completedState,hEq,ite_true,ite_false]
    simp [copied,relocateState,result,stored,divided,difference,loaded,
      compared_memory,compared_indices s 15 (by decide) (by decide),
      compared_indices s 16 (by decide) (by decide),compared_indices s 17 (by decide) (by decide),
      compared_indices s 18 (by decide) (by decide),compared_indices s 19 (by decide) (by decide),
      complexWord,Complex.div_re,Complex.div_im,Complex.normSq_apply,add_div,sub_div]

end NLANodewiseCompletion
