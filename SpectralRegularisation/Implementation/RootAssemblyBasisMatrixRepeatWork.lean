module


public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixFrameWork
public import SpectralRegularisation.Implementation.ComplexConstantFillWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement

def repeatArgs (p:ℕ):List Assignment:=[.literal 40 0,.add 16 p 40,.mul 0 150082 150082]
def repeatAt (p:ℕ):=sequenceProgram (program (repeatArgs p)) NLAComplexConstantFill.fillProgram

/-- Fill every entry of an ordinary square matrix with one complex value,
including the all-ones matrix needed by the full spectral-difference formula. -/
theorem repeat_at (p:ℕ) (s:MachineState) (pHi:47200≤p):
    let n:=s.indices 150082
    let a:=s.indices p
    let z:ℂ:=⟨s.registers 8,s.registers 9⟩
    ∃ f,execute (repeatAt p) (6*(n*n)+8) {s with pc:=0}=some f ∧ Halted (repeatAt p) f ∧
      readMatrix f.memory a n=(fun _ _ => z) ∧
      (∀ j,j<a ∨ a+2*(n*n)≤j → f.memory j=s.memory j) ∧
      (∀ j,47200≤j → f.indices j=s.indices j) ∧ f.registers=s.registers:=by
  intro n a z
  let g:=run (repeatArgs p) {s with pc:=0}
  have cfg:=program_correct (repeatArgs p) {s with pc:=0} rfl
  have data:g.indices 0=n*n ∧ g.indices 16=a:=by
    simp [g,n,a,repeatArgs,run,applyAssignment,destination,value,Function.update_apply]
    omega
  have gm:g.memory=s.memory:=run_memory _ _
  have gr:g.registers=s.registers:=run_reals _ _
  obtain ⟨f,ex,hf,_,values,frame,idx,reg,_⟩:=NLAComplexConstantFill.fillProgram_correct (n*n) a z {g with pc:=0}
    rfl data.1 data.2 (by change (⟨g.registers 8,g.registers 9⟩:ℂ)=z;rw [gr])
  have both:=execute_sequence _ _ {s with pc:=0} g f _ _ cfg.1 cfg.2.1 ex
  refine ⟨_,?_,halted_sequence _ _ _ hf,?_,fun j hj=>(frame j hj).trans (congrFun gm _),?_,reg.trans gr⟩
  · have size:(repeatArgs p).length=3:=rfl
    rw [size] at both
    exact (show 3+1+(6*(n*n)+4)=6*(n*n)+8 by omega) ▸ both
  · ext i j
    change readMatrix f.memory a n i j=z
    rw [NLARootSeedDualRowsMeaning.readMatrix_entry]
    apply values
    have low:=NLAMatrixMemoryRefinement.rowMajor_lt n i.val j.val i.isLt j.isLt
    rwa [Nat.mul_comm n i.val] at low
  · intro j hj
    have unchanged:g.indices j=s.indices j:=by apply run_index_outside;simp [repeatArgs,destination];omega
    exact (idx j (by omega)).trans unchanged

end NLARootAssemblyBasisWrite
end
