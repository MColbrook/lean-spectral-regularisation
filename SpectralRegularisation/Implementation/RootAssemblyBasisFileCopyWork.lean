module


public import SpectralRegularisation.Implementation.RootAssemblyBasisFileAxpyWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixMoveWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLARootAssemblyBasisWrite NLAMatrixMemoryRefinement

def move (a d:Cell):=moveAt (key a) (key d)
def assign {n:ℕ} (a d:Cell) (M:File n):File n:=Function.update M d (M a)

/-- Copying between distinct named squares works in either address order. -/
theorem move_runs (n base:ℕ) (a d:Cell) (ne:a≠d):
    Runs n base (move a d) (12*(n*n)+13) (assign a d):=by
  intro s setup
  have hn:=setup.dimension
  subst n
  obtain ⟨t,f,ex,hf,time,value,frame,idx,reg⟩:=move_at (key a) (key d) s
    (le_trans (by decide : 47200≤60600) (key_high a))
    (le_trans (by decide : 47200≤60600) (key_high d)) (disjoint_room setup a d ne).symm
  simp only [setup.pointers] at value frame time
  obtain ⟨file,external⟩:=one_write s f d _ value frame
  exact ⟨_,_,ex,hf,time,file,external,fun i hi=>idx _ (by omega),fun i hi=>reg _ (by omega)⟩

end NLARootAssemblyBasisFile
end
