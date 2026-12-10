module


public import SpectralRegularisation.Implementation.RootAssemblyPaddedWindowMatricesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLARootAssemblyPaddedBasis

def childFactor (inverse:Bool):ℕ:=if inverse then 4 else 2
def childBasisAddress (inverse:Bool) (d ptr:ℕ):=ptr+childFactor inverse*(d*d)+2*d
def childWindowArgs (inverse:Bool) (dest:ℕ):List Assignment:=[.literal 40 0,.literal 41 2,
  .literal 42 (childFactor inverse),.mul 43 114013 114013,.mul 43 42 43,.mul 44 41 114013,
  .add 43 150100 43,.add 150148 43 44,.add 150149 dest 40,
  .add 150144 114013 40,.add 150145 114013 40,.sub 150146 150082 114013,.add 150147 150146 40]
def prepareChild (inverse:Bool) (dest:ℕ):=sequenceProgram (program (childWindowArgs inverse dest)) padWindow

/-- Fetch either basis from the physically returned child packet and embed
it in its lower-right parent square. Both leading offsets are computed from
the parent and child orders. -/
theorem prepare_child (inverse:Bool) (dest:ℕ) (s:MachineState) (qHi:150200≤dest)
    {n m d:ℕ} (dim:s.indices 150082=n) (child:s.indices 114013=d) (size:m+d=n)
    (q:Fin m ⊕ Fin d ≃ Fin n) (low:∀ i:Fin m,(q (.inl i)).val=i.val)
    (high:∀ i:Fin d,(q (.inr i)).val=m+i.val)
    (room:childBasisAddress inverse d (s.indices 150100)+d*(2*d)≤s.indices dest):
    let base:=childBasisAddress inverse d (s.indices 150100)
    ∃ t f,execute (prepareChild inverse dest) t {s with pc:=0}=some f ∧ Halted (prepareChild inverse dest) f ∧
      t≤8*(n*n)+d*(12*d+16)+63 ∧ readMatrix f.memory (s.indices dest) n=
        trailing q (readMatrix s.memory base d) ∧
      (∀ j,j<s.indices dest ∨ s.indices dest+2*(n*n)≤j → f.memory j=s.memory j) ∧
      (∀ j,47200≤j → j<150144 ∨ 150149<j → f.indices j=s.indices j) ∧ (∀ j,9≤j → f.registers j=s.registers j):=by
  intro base
  let g:=run (childWindowArgs inverse dest) {s with pc:=0}
  have meq:n-d=m:=by omega
  have cfg:=program_correct (childWindowArgs inverse dest) {s with pc:=0} rfl
  have conf:WindowConfig g n d d m m:=by
    constructor <;> simp [g,childWindowArgs,run,applyAssignment,destination,value,dim,child,meq]
  have args:g.indices 150148=base ∧ g.indices 150149=s.indices dest:=by
    simp [g,base,childBasisAddress,childWindowArgs,run,applyAssignment,destination,value,child,Function.update_apply]
    all_goals first | omega | (split_ifs <;> omega)
  have gm:g.memory=s.memory:=run_memory _ _
  have gr:g.registers=s.registers:=run_reals _ _
  obtain ⟨t,f,ex,hf,time,mat,frame,idx,reg⟩:=child_at g conf q low high size
    (by simpa only [args.1,args.2] using room)
  have both:=execute_sequence _ _ {s with pc:=0} g f _ _ cfg.1 cfg.2.1 ex
  refine ⟨_,_,both,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_⟩
  · have len:(childWindowArgs inverse dest).length=13:=rfl
    change (childWindowArgs inverse dest).length+1+t≤_
    omega
  · change readMatrix f.memory (s.indices dest) n=_
    simpa only [args.1,args.2,gm] using mat
  · intro j hj
    exact (frame j (by simpa only [args.2] using hj)).trans (congrFun gm _)
  · intro j hj outside
    have unchanged:g.indices j=s.indices j:=by apply run_index_outside;simp [childWindowArgs,destination];omega
    exact (idx j hj).trans unchanged
  · intro j hj
    exact (reg j hj).trans (congrFun gr _)

end NLARootAssemblyBasisWrite
end
