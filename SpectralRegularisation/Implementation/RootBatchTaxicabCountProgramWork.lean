module

public import SpectralRegularisation.Implementation.RootBatchTaxicabCountLoopWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
namespace NLARootBatchTaxicabCount
open DeterministicSpectralRegularisation

def published (s : MachineState) : MachineState :=
  {s with pc := 30, indices := Function.update s.indices 31 (s.indices 131404)}

theorem finish_count {a s : MachineState} (h : AtRow a s (a.indices 0)) :
    execute program 2 s = some (published s) ∧ Halted program (published s) := by
  simp [execute,step,program,published,Halted,h.pc,h.cursor,h.dimension,h.zero]

theorem prefix_count_eq (a : MachineState) (k : ℕ) :
    prefixCount a k =
      ((List.range k).filter (fun i => decide (a.registers 114001 ^ 2 < scoreAt a i))).length := by
  induction k with
  | zero => simp [prefixCount]
  | succ k ih =>
    by_cases h : a.registers 114001 ^ 2 < scoreAt a k <;>
      simp [prefixCount,List.range_succ,ih,h]

theorem count_program_correct (a : MachineState) (pc : a.pc = 0) (live : Inputs a) :
    ∃ t f, execute program t a = some f ∧ Halted program f ∧ t ≤ 17*a.indices 0+14 ∧
      f.indices 114011 = a.indices 31 ∧ f.indices 31 = a.indices 31+2*a.indices 0 ∧
      f.indices 114013 =
        ((List.range (a.indices 0)).filter (fun i => decide (a.registers 114001 ^ 2 < scoreAt a i))).length ∧
      (∀ i, i < a.indices 0 → f.memory (f.indices 114011+2*i) = scoreAt a i ∧
        f.memory (f.indices 114011+2*i+1) = 0) ∧
      (∀ i, i < a.indices 31 ∨ f.indices 31 ≤ i → f.memory i = a.memory i) ∧
      (∀ i, i ≠ 31 → protectedIndex i → f.indices i = a.indices i) ∧
      (∀ i, i < 131400 ∨ 131416 < i → f.registers i = a.registers i) := by
  obtain ⟨u,s,cost,body,h⟩ := run_rows a live (a.indices 0) le_rfl
  obtain ⟨last,halt⟩ := finish_count h
  have ptr : (published s).indices 114011 = a.indices 31 := by simpa [published] using h.base
  have frontier : (published s).indices 31 = a.indices 31+2*a.indices 0 := by
    simpa [published] using h.destination
  refine ⟨12+(u+2),published s,?_,halt,by omega,ptr,frontier,?_,?_,?_,?_,h.reals⟩
  · rw [execute_add,initialize_count a pc,Option.bind_some,execute_add,body,Option.bind_some,last]
  · simpa [published,prefix_count_eq] using h.count
  · intro i hi
    rw [ptr]
    exact h.scores i hi
  · intro i hi
    rw [frontier] at hi
    exact h.memory i hi
  · intro i n prot
    simpa [published,n] using h.indices i prot

end NLARootBatchTaxicabCount
end
