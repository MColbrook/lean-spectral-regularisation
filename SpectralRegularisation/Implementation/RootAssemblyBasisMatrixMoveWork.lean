module


public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement

def moveArgs (src dest:ℕ):List Assignment:=[.literal 40 0,.literal 41 2,.mul 0 150082 150082,
  .mul 0 41 0,.add 15 src 40,.add 16 dest 40]
def moveAt (src dest:ℕ):=sequenceProgram (program (moveArgs src dest)) copyWordsProgram

/-- Publish one physically calculated matrix to its final parent slot, with
an explicit frame for the adjacent spectrum and the other basis. -/
theorem move_at (src dest:ℕ) (s:MachineState) (pHi:47200≤src) (qHi:47200≤dest)
    (room:s.indices dest+2*(s.indices 150082*s.indices 150082)≤s.indices src ∨
      s.indices src+2*(s.indices 150082*s.indices 150082)≤s.indices dest):
    let n:=s.indices 150082
    let x:=s.indices src
    let a:=s.indices dest
    ∃ t f,execute (moveAt src dest) t {s with pc:=0}=some f ∧ Halted (moveAt src dest) f ∧
      t≤12*(n*n)+13 ∧ readMatrix f.memory a n=readMatrix s.memory x n ∧
      (∀ j,j<a ∨ a+2*(n*n)≤j → f.memory j=s.memory j) ∧
      (∀ j,47200≤j → f.indices j=s.indices j) ∧ (∀ j,9≤j → f.registers j=s.registers j):=by
  intro n x a
  let g:=run (moveArgs src dest) {s with pc:=0}
  have cfg:=program_correct (moveArgs src dest) {s with pc:=0} rfl
  have data:g.indices 0=2*(n*n) ∧ g.indices 15=x ∧ g.indices 16=a:=by
    simp [g,n,x,a,moveArgs,run,applyAssignment,destination,value,Function.update_apply]
    split_ifs <;> omega
  obtain ⟨t,f,ex,hf,words,frame,_,idx,time⟩:=copyWordsProgram_correct (2*(n*n)) x a {g with pc:=0}
    rfl data.1 data.2.1 data.2.2 room
  have both:=execute_sequence _ _ {s with pc:=0} g f _ _ cfg.1 cfg.2.1 ex
  have gm:g.memory=s.memory:=run_memory _ _
  have gr:g.registers=s.registers:=run_reals _ _
  refine ⟨_,_,both,halted_sequence _ _ _ hf,?_,?_,fun j hj=>(frame j hj).trans (congrFun gm _),?_,?_⟩
  · have size:(moveArgs src dest).length=6:=rfl
    change (moveArgs src dest).length+1+t≤12*(n*n)+13
    omega
  · ext i j
    change readMatrix f.memory a n i j=readMatrix s.memory x n i j
    rw [NLARootSeedDualRowsMeaning.readMatrix_entry,NLARootSeedDualRowsMeaning.readMatrix_entry]
    have low:=NLAMatrixMemoryRefinement.rowMajor_lt n i.val j.val i.isLt j.isLt
    rw [Nat.mul_comm n i.val] at low
    apply Complex.ext
    · simpa only [NLAPolynomialDegree.readComplex,gm] using words (2*(i.val*n+j.val)) (by omega)
    · simpa only [NLAPolynomialDegree.readComplex,gm,Nat.add_assoc] using words (2*(i.val*n+j.val)+1) (by omega)
  · intro j hj
    have unchanged:g.indices j=s.indices j:=by apply run_index_outside;simp [moveArgs,destination];omega
    exact (idx j (by omega)).trans unchanged
  · intro j hj
    exact (NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 9 _ {g with pc:=0} f
      (by unfold NLARealRegisterFrames.programRealWritesBelow;decide) ex j hj).trans (congrFun gr _)

end NLARootAssemblyBasisWrite
end
