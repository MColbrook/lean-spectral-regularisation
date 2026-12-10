module


public import SpectralRegularisation.Implementation.RootAssemblyConjugateArgsWork
public import SpectralRegularisation.Implementation.RootSeedColumnTransposeExactWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation Matrix NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement
open NLAOrdinaryRectangularTransposeProgram NLAOrdinaryRectangularTransposeData

def transposeArgs (p q:ℕ):List Assignment:=[
  .literal 3204 0,.add 3200 150082 3204,.add 3201 150082 3204,
  .add 3202 p 3204,.add 3203 q 3204]
def transposeAt (p q:ℕ):=sequenceProgram (program (transposeArgs p q)) transposeProgram

/-- The transpose is the ordinary (nonconjugate) transpose, as required for dual rows. -/
theorem transpose_at (p q:ℕ) (s:MachineState) (pHi:3260≤p) (qHi:3260≤q)
    (pos:0<s.indices 150082) (room:s.indices p+2*(s.indices 150082*s.indices 150082)≤s.indices q):
    let n:=s.indices 150082
    let dest:=s.indices q
    ∃ (t:ℕ) (f:MachineState),execute (transposeAt p q) t {s with pc:=0}=some f ∧ Halted (transposeAt p q) f ∧
      t≤6+transposeClock n n ∧ readMatrix f.memory dest n=(readMatrix s.memory (s.indices p) n).transpose ∧
      (∀ j,j<dest ∨ dest+2*(n*n)≤j → f.memory j=s.memory j) ∧ (∀ j,3260≤j → f.indices j=s.indices j) ∧
      (∀ j,1≤j → f.registers j=s.registers j):=by
  intro n dest
  let g:=run (transposeArgs p q) {s with pc:=0}
  have conf:Inputs n n (s.indices p) dest g:=by
    constructor <;> simp [g,n,dest,transposeArgs,run,applyAssignment,destination,value,Function.update_apply]
    all_goals split_ifs <;> omega
  have cfg:=program_correct (transposeArgs p q) {s with pc:=0} rfl
  have gm:g.memory=s.memory:=run_memory _ _
  have fit:NLARootSeedColumnTransposeExact.DisjointSpan n n (s.indices p) dest:=Or.inr ⟨by simpa [n,dest,Nat.mul_assoc] using room,pos⟩
  obtain ⟨t,f,ex,hf,_,ct,_,_,_,_,data,frame,idx,reg⟩:=NLARootSeedColumnTransposeExact.transposeProgram_correct n n (s.indices p) dest fit {g with pc:=0} rfl ⟨conf.rowCount,conf.columnCount,conf.sourceBase,conf.outputBase⟩
  have both:=execute_sequence (program (transposeArgs p q)) transposeProgram {s with pc:=0} g f _ _ cfg.1 cfg.2.1 ex
  refine ⟨_,_,both,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_⟩
  · have size:(transposeArgs p q).length=5:=rfl;omega
  · ext i j
    rw [Matrix.transpose_apply]
    change readMatrix f.memory dest n i j=_
    rw [NLARootSeedDualRowsMeaning.readMatrix_entry,NLARootSeedDualRowsMeaning.readMatrix_entry]
    have eq:=data i.val i.isLt j.val j.isLt
    simpa only [NLAToomStridedGather.complexWord,NLAPolynomialDegree.readComplex,gm,Nat.mul_comm n i.val,Nat.mul_comm n j.val] using eq
  · intro j hj;exact (frame _ (by simpa [Nat.mul_assoc] using hj)).trans (congrFun gm j)
  · intro j hj
    have unchanged:g.indices j=s.indices j:=by apply run_index_outside;simp [transposeArgs,destination];omega
    exact (idx j hj).trans unchanged
  · intro j hj;exact (reg j hj).trans (congrFun (run_reals (transposeArgs p q) {s with pc:=0}) j)

end NLARootAssemblyBasisWrite
end
