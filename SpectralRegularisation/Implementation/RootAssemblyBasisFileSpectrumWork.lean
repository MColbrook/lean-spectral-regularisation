module


public import SpectralRegularisation.Implementation.RootAssemblyBasisFileFromWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixDiagonalWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLARootAssemblyBasisWrite NLAMatrixMemoryRefinement NLABalancedRecoveryStageSequence NLANaturalIndexCode

def vectorArgs:List Assignment:=[.literal 40 2,.mul 41 150082 40,.sub 50040 150136 41]
def spectralDiagonal:=sequenceProgram (program vectorArgs) (diagonalAt 50040 (key 16))

/-- The diagonal is formed from the physical eigenvalue vector immediately
preceding the first basis product. -/
theorem stored_diagonal {n base:ℕ} (s:MachineState) (layout:Layout n base s)
    (room:s.indices 150136≤base) (space:2*n≤s.indices 150136):
    let v:Fin n→ℂ:=fun i=>NLAPolynomialDegree.readComplex s.memory (s.indices 150136-2*n) i.val
    From n base spectralDiagonal (1000*(n+1)^2+9) s (Function.update (contents n base s) 16 (Matrix.diagonal v)):=by
  intro v
  let g:=run vectorArgs {s with pc:=0}
  have entered:=program_correct vectorArgs {s with pc:=0} rfl
  have cfg:g.indices 150082=n ∧ g.indices 50040=s.indices 150136-2*n ∧ g.indices (key 16)=slot base n 16:=by
    simp [g,vectorArgs,run,applyAssignment,destination,value,layout.dimension,key,Function.update_apply]
    have ptr:=layout.pointers 16
    change s.indices 150216=slot base n 16 at ptr
    simpa [Nat.mul_comm] using ptr
  obtain ⟨dimension,vec,pointer⟩:=cfg
  have gm:g.memory=s.memory:=run_memory _ _
  have gr:g.registers=s.registers:=run_reals _ _
  have begin:base≤slot base n 16:=by simp [slot]
  obtain ⟨t,f,ex,hf,time,mat,frame,idx,reg⟩:=diagonal_at 50040 (key 16) g (by decide) (by decide)
    (by rw [dimension,vec,pointer];omega)
  have matrix:readMatrix f.memory (slot base n 16) n=Matrix.diagonal v:=by
    change readMatrix f.memory (g.indices (key 16)) (g.indices 150082)=
      Matrix.diagonal (fun i:Fin (g.indices 150082)=>NLAPolynomialDegree.readComplex g.memory (g.indices 50040) i.val) at mat
    rw [dimension] at mat
    simpa only [pointer,vec,gm,v] using mat
  have frames:∀ z,z<slot base n 16 ∨ slot base n 16+2*(n*n)≤z → f.memory z=s.memory z:=by
    simpa only [pointer,dimension,gm] using frame
  obtain ⟨file,external⟩:=one_write s f 16 _ matrix frames
  have both:=execute_sequence _ _ {s with pc:=0} g f _ _ entered.1 entered.2.1 ex
  have cost:t≤1000*(n+1)^2+5:=by simpa only [dimension] using time
  refine ⟨_,_,both,halted_sequence _ _ _ hf,?_,file,external,?_,fun i hi=>(reg i (by omega)).trans (congrFun gr i)⟩
  · change 3+1+t≤_;omega
  · intro i hi
    have unchanged:g.indices i=s.indices i:=by
      apply run_index_outside
      simp [vectorArgs,destination]
      omega
    exact (idx i (by omega)).trans unchanged

end NLARootAssemblyBasisFile
end
