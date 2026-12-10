module

public import SpectralRegularisation.Implementation.GeneralRectangularProductRootWork
public import SpectralRegularisation.Implementation.VectorSquaredSumLoopWork

@[expose] public section

/-! Store the exact squared-sum REAL64 as one paired real word. The
ordinary five-instruction program writes a literal zero imaginary word.
All loads/guards/frames are exposed; no native evaluation is trusted. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsScalar
open DeterministicSpectralRegularisation NLAPolynomialDegree

def storeProgram : Program := [
  .literal 0 0 1,.write 113660 64 2,
  .indexAdd 113661 113660 113691 3,.write 113661 0 4,.halt]

def stored (initial : MachineState) : MachineState :=
  {initial with
    pc:=4
    registers:=Function.update initial.registers 0 0
    indices:=Function.update initial.indices 113661 (initial.indices 113660+1)
    memory:=Function.update (Function.update initial.memory (initial.indices 113660)
      (initial.registers 64)) (initial.indices 113660+1) 0}

theorem store_execute (initial : MachineState) (hp : initial.pc=0)
    (hOne : initial.indices 113691=1) : execute storeProgram 4 initial=some (stored initial) := by
  simp [execute,step,storeProgram,hp,hOne,stored]

theorem store_correct (initial : MachineState) (hp : initial.pc=0)
    (hOne : initial.indices 113691=1) :
    ∃ final,execute storeProgram 4 initial=some final ∧ Halted storeProgram final ∧
      final.pc=4 ∧
      readComplex final.memory (initial.indices 113660) 0=(initial.registers 64:ℂ) ∧
      (∀ address,address≠initial.indices 113660 → address≠initial.indices 113660+1 →
        final.memory address=initial.memory address) ∧
      (∀ i,i≠113661 → final.indices i=initial.indices i) ∧
      (∀ i,i≠0 → final.registers i=initial.registers i) := by
  refine ⟨stored initial,store_execute initial hp hOne,rfl,rfl,?_,?_,?_,?_⟩
  · apply Complex.ext <;> simp [readComplex,stored,
      Function.update_of_ne (by omega : initial.indices 113660≠initial.indices 113660+1)]
  · intro a h0 h1
    simp [stored,Function.update_of_ne h0,Function.update_of_ne h1]
  · intro i hi
    simp [stored,Function.update_of_ne hi]
  · intro i hi
    simp [stored,Function.update_of_ne hi]

end NLALocalIterationCandidateStatisticsScalar
end
