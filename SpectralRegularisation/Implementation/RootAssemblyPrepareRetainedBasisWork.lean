module


public import SpectralRegularisation.Implementation.RootAssemblyPaddedWindowMatricesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLARootAssemblyPaddedBasis

def retainedWindowArgs (source dest:ℕ):List Assignment:=[.literal 40 0,
  .sub 150144 150082 114013,.add 150145 150082 40,.literal 150146 0,.literal 150147 0,
  .add 150148 source 40,.add 150149 dest 40]
def prepareRetained (source dest:ℕ):=sequenceProgram (program (retainedWindowArgs source dest)) padWindow

/-- Configure the retained square directly from the parent and exceptional
orders, and crop the actual gathered matrix at the supplied source slot. -/
theorem prepare_retained (source dest:ℕ) (s:MachineState) (pHi:150200≤source) (qHi:150200≤dest)
    {n m d:ℕ} (dim:s.indices 150082=n) (child:s.indices 114013=d) (size:m+d=n)
    (q:Fin m ⊕ Fin d ≃ Fin n) (low:∀ i:Fin m,(q (.inl i)).val=i.val)
    (high:∀ i:Fin d,(q (.inr i)).val=m+i.val) (room:s.indices source+m*(2*n)≤s.indices dest):
    ∃ t f,execute (prepareRetained source dest) t {s with pc:=0}=some f ∧ Halted (prepareRetained source dest) f ∧
      t≤8*(n*n)+m*(12*m+16)+57 ∧ readMatrix f.memory (s.indices dest) n=
        leading q (readMatrix s.memory (s.indices source) n) ∧
      (∀ j,j<s.indices dest ∨ s.indices dest+2*(n*n)≤j → f.memory j=s.memory j) ∧
      (∀ j,47200≤j → j<150144 ∨ 150149<j → f.indices j=s.indices j) ∧ (∀ j,9≤j → f.registers j=s.registers j):=by
  let g:=run (retainedWindowArgs source dest) {s with pc:=0}
  have meq:n-d=m:=by omega
  have cfg:=program_correct (retainedWindowArgs source dest) {s with pc:=0} rfl
  have conf:WindowConfig g n m n 0 0:=by
    constructor <;> simp [g,retainedWindowArgs,run,applyAssignment,destination,value,dim,child,meq]
  have args:g.indices 150148=s.indices source ∧ g.indices 150149=s.indices dest:=by
    simp [g,retainedWindowArgs,run,applyAssignment,destination,value,Function.update_apply]
    all_goals first | omega | (split_ifs <;> omega)
  have gm:g.memory=s.memory:=run_memory _ _
  have gr:g.registers=s.registers:=run_reals _ _
  obtain ⟨t,f,ex,hf,time,mat,frame,idx,reg⟩:=leading_at g conf q low high (by omega)
    (by simpa only [args.1,args.2] using room)
  have both:=execute_sequence _ _ {s with pc:=0} g f _ _ cfg.1 cfg.2.1 ex
  refine ⟨_,_,both,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_⟩
  · have len:(retainedWindowArgs source dest).length=7:=rfl
    change (retainedWindowArgs source dest).length+1+t≤_
    omega
  · change readMatrix f.memory (s.indices dest) n=_
    simpa only [args.1,args.2,gm] using mat
  · intro j hj
    exact (frame j (by simpa only [args.2] using hj)).trans (congrFun gm _)
  · intro j hj outside
    have unchanged:g.indices j=s.indices j:=by apply run_index_outside;simp [retainedWindowArgs,destination];omega
    exact (idx j hj).trans unchanged
  · intro j hj
    exact (reg j hj).trans (congrFun gr _)

end NLARootAssemblyBasisWrite
end
