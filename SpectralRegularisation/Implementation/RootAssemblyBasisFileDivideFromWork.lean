module


public import SpectralRegularisation.Implementation.RootAssemblyBasisFileFromWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisFileMultiplyWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixDivideWork
public import SpectralRegularisation.Implementation.RootAssemblyPaddedBasisReindexWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLARootAssemblyBasisWrite NLARootAssemblyPaddedBasis NLAMatrixMemoryRefinement

def divideCorrection:=divideAt (key 9) (key 7) (key 10)
def corrected {n:ℕ} (vals:Fin n→ℂ) (M:File n):File n:=
  Function.update M 10 (dividedMatrix vals (M 9))

theorem divide_from {n base:ℕ} (s:MachineState) (layout:Layout n base s) (hn:0<n)
    (vals:Fin n→ℂ) (apart:Function.Injective vals) (den:(contents n base s) 7=squareDivisor vals):
    From n base divideCorrection (31*(n*n)+15) s (corrected vals (contents n base s)):=by
  have div:readMatrix s.memory (s.indices (key 7)) n=squareDivisor vals:=by
    rw [layout.pointers];exact den
  have sep (i:Cell) (h:i<(10:Cell)):s.indices (key i)+2*(n*n)≤s.indices (key 10):=by
    have r:=ordered_room layout i 10 h
    simpa only [layout.dimension] using r
  obtain ⟨t,f,ex,hf,time,value,frame,idx,reg⟩:=divide_at (key 9) (key 7) (key 10) n s
    (by decide) (by decide) (by decide) layout.dimension hn vals apart div
    (sep 9 (by decide)) (sep 7 (by decide))
  simp only [layout.pointers] at value frame
  obtain ⟨file,external⟩:=one_write s f 10 _ value frame
  exact ⟨_,_,ex,hf,time,file,external,fun i hi=>idx _ (by omega),fun i hi=>reg _ (by omega)⟩

end NLARootAssemblyBasisFile
end
