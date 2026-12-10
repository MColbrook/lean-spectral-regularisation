module


public import SpectralRegularisation.Implementation.RootAssemblyBasisFileMultiplyWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixTransposeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLARootAssemblyBasisWrite NLAMatrixMemoryRefinement

def transposed {n:ℕ} (a b:Cell) (M:File n):File n:=Function.update M b (M a).transpose

theorem transpose_runs (n base:ℕ) (a b:Cell) (later:a<b) (hn:0<n):
    Runs n base (transposeAt (key a) (key b)) (6+NLAOrdinaryRectangularTransposeProgram.transposeClock n n) (transposed a b):=by
  intro s setup
  have dimension:=setup.dimension
  subst n
  obtain ⟨t,f,ex,hf,time,mat,frame,idx,reg⟩:=transpose_at (key a) (key b) s
    (by dsimp [key];omega) (by dsimp [key];omega) hn (ordered_room setup a b later)
  simp only [setup.pointers] at mat frame
  obtain ⟨file,external⟩:=one_write s f b _ mat frame
  exact ⟨_,_,ex,hf,time,file,external,fun i hi=>idx _ (by omega),fun i hi=>reg _ (by omega)⟩

end NLARootAssemblyBasisFile
end
