module


public import SpectralRegularisation.Implementation.RootAssemblyDiagonalShiftStepWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyShiftWrite
open DeterministicSpectralRegularisation

/-- Adding the scalar to a complex strided diagonal costs ten
ordinary RAM steps per diagonal entry. The off-diagonal words are preserved. -/
theorem diagonal_write (s:MachineState) (stride:2≤s.indices 115) :
    let d:=s.indices 114
    let a:=s.indices 111
    let w:=s.indices 115
    ∃ o,execute diagonalShift (2+10*d+1) {s with pc:=0}=some o ∧ Halted diagonalShift o ∧
      (∀ j,118≤j → o.indices j=s.indices j) ∧ (∀ j,2≤j → o.registers j=s.registers j) ∧
      (∀ i,i<d → o.memory (a+i*w)=s.memory (a+i*w)+s.registers 8) ∧
      (∀ i,i<d → o.memory (a+i*w+1)=s.memory (a+i*w+1)+s.registers 13) ∧
      ∀ j,(∀ i,i<d → j≠a+i*w ∧ j≠a+i*w+1) → o.memory j=s.memory j := by
  intro d a w
  let g:={s with pc:=2,indices:=Function.update (Function.update s.indices 113 1) 117 0}
  have start:execute diagonalShift 2 {s with pc:=0}=some g:=by simp [execute,step,diagonalShift,g]
  have first:Diagonal s 0 g:=by
    constructor
    · rfl
    · simp [g]
    · simp [g]
    · simp [g]
    · intro j h1 h2 h3 h4;simp [g,h2,h4]
    · intro j _;rfl
    · intro i h;omega
    · intro i h;omega
    · intro j _;rfl
  have loop (k:ℕ) (hk:k≤d) : ∃ f,execute diagonalShift (2+10*k) {s with pc:=0}=some f ∧ Diagonal s k f := by
    induction k with
    | zero => exact ⟨g,by simpa using start,first⟩
    | succ k ih =>
      obtain ⟨f,ex,ok⟩:=ih (by omega)
      have bound:f.indices 117<f.indices 114:=by
        rw [ok.count,ok.ix 114 (by decide) (by decide) (by decide) (by decide)]
        omega
      refine ⟨bumped f,?_,diagonal_succ ok stride⟩
      rw [show 2+10*(k+1)=2+10*k+10 by omega,execute_add,ex,Option.bind_some]
      exact diagonal_step f ok.pc ok.one bound
  obtain ⟨f,ex,ok⟩:=loop d le_rfl
  have no:¬f.indices 117<f.indices 114:=by
    rw [ok.count,ok.ix 114 (by decide) (by decide) (by decide) (by decide)]
    exact lt_irrefl d
  let o:={f with pc:=12}
  refine ⟨o,?_,rfl,?_,ok.reals,ok.realWord,ok.imagWord,ok.frame⟩
  · rw [execute_add,ex,Option.bind_some]
    simp [execute,step,diagonalShift,ok.pc,no,o]
  · intro j hj
    exact ok.ix j (by omega) (by omega) (by omega) (by omega)

end NLARootAssemblyShiftWrite
end
