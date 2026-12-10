module


public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixFrameWork
public import SpectralRegularisation.Implementation.RootDiagonalMatrixExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLAPolynomialDegree

def diagonalArgs (p q:ℕ):List Assignment:=[.literal 40 0,.add 0 150082 40,.add 15 p 40,.add 16 q 40]
def diagonalAt (p q:ℕ):=sequenceProgram (program (diagonalArgs p q)) NLARootDiagonalMatrix.diagonalProgram

/-- Turn the already stored eigenvalue list into the diagonal factor used
in the matrix of spectral differences. Both real words of every off-diagonal
entry are initialized by the existing diagonal writer. -/
theorem diagonal_at (p q:ℕ) (s:MachineState) (pHi:47200≤p) (qHi:47200≤q)
    (room:s.indices p+2*s.indices 150082≤s.indices q):
    let n:=s.indices 150082
    let x:=s.indices p
    let a:=s.indices q
    ∃ t f,execute (diagonalAt p q) t {s with pc:=0}=some f ∧ Halted (diagonalAt p q) f ∧
      t≤1000*(n+1)^2+5 ∧ readMatrix f.memory a n=Matrix.diagonal (fun i:Fin n=>NLAPolynomialDegree.readComplex s.memory x i.val) ∧
      (∀ j,j<a ∨ a+2*(n*n)≤j → f.memory j=s.memory j) ∧
      (∀ j,47200≤j → f.indices j=s.indices j) ∧ (∀ j,2≤j → f.registers j=s.registers j) := by
  intro n x a
  let g:=run (diagonalArgs p q) {s with pc:=0}
  have cfg:=program_correct (diagonalArgs p q) {s with pc:=0} rfl
  have data:g.indices 0=n ∧ g.indices 15=x ∧ g.indices 16=a:=by
    simp [g,n,x,a,diagonalArgs,run,applyAssignment,destination,value,Function.update_apply]
    split_ifs <;> omega
  obtain ⟨t,f,ex,hf,time,out⟩:=NLARootDiagonalMatrix.diagonalProgram_correct n x a {g with pc:=0}
    rfl data.1 data.2.1 data.2.2 (Or.inl room)
  have both:=execute_sequence _ _ {s with pc:=0} g f _ _ cfg.1 cfg.2.1 ex
  have gm:g.memory=s.memory:=run_memory _ _
  have gr:g.registers=s.registers:=run_reals _ _
  refine ⟨_,_,both,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_⟩
  · have size:(diagonalArgs p q).length=4:=rfl
    change (diagonalArgs p q).length+1+t≤1000*(n+1)^2+5
    omega
  · ext i j
    change readMatrix f.memory a n i j=_
    rw [NLARootSeedDualRowsMeaning.readMatrix_entry]
    simpa only [gm] using congrFun (congrFun out.matrix i) j
  · intro j hj
    exact (out.outside j (by simpa only [Nat.mul_assoc] using hj)).trans (congrFun gm _)
  · intro j hj
    have unchanged:g.indices j=s.indices j:=by apply run_index_outside;simp [diagonalArgs,destination];omega
    exact (out.indices j (by omega)).trans unchanged
  · intro j hj
    exact (out.reals j hj).trans (congrFun gr _)

end NLARootAssemblyBasisWrite
end
