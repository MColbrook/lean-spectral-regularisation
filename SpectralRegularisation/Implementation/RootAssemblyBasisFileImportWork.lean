module


public import SpectralRegularisation.Implementation.RootAssemblyBasisFileFromWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixMoveWork
public import SpectralRegularisation.Implementation.PolynomialMatrixPointMemoryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLARootAssemblyBasisWrite NLAMatrixMemoryRefinement NLABalancedRecoveryStageSequence

theorem import_matrix {n base:ℕ} (p:ℕ) (d:Cell) (s:MachineState) (layout:Layout n base s)
    (ph:47200≤p) (room:s.indices p+2*(n*n)≤base):
    From n base (moveAt p (key d)) (12*(n*n)+13) s
      (Function.update (contents n base s) d (readMatrix s.memory (s.indices p) n)):=by
  have hn:=layout.dimension
  subst n
  have lower:base≤s.indices (key d):=by rw [layout.pointers];simp [slot]
  obtain ⟨t,f,ex,hf,time,value,frame,idx,reg⟩:=move_at p (key d) s ph (by dsimp [key];omega)
    (Or.inr (room.trans lower))
  simp only [layout.pointers] at value frame
  obtain ⟨file,external⟩:=one_write s f d _ value frame
  exact ⟨_,_,ex,hf,time,file,external,fun i hi=>idx i (by omega),fun i hi=>reg i (by omega)⟩

/-- Prefix words are preserved by every file operation, so later imports
refer to the same original matrices throughout the calculation. -/
theorem low_matrix {n base:ℕ} (s f:MachineState) (p:ℕ) (room:p+2*(n*n)≤base)
    (fr:∀ z,External n base z → f.memory z=s.memory z):
    readMatrix f.memory p n=readMatrix s.memory p n:=by
  apply NLAPolynomialMatrixPointMemory.readMatrix_congr
  intro z lo hi
  rw [Nat.mul_assoc] at hi
  exact fr _ (Or.inl (by omega))

def importParents:=sequenceProgram (moveAt 91065 (key 4)) (sequenceProgram (moveAt 91063 (key 5)) (moveAt 91064 (key 6)))

def imported {n:ℕ} (M:File n) (T S J:CMatrix n):File n:=
  Function.update (Function.update (Function.update M 4 T) 5 S) 6 J

theorem import_parents {n base:ℕ} (s:MachineState) (layout:Layout n base s)
    (room:∀ i,i=91065 ∨ i=91063 ∨ i=91064 → s.indices i+2*(n*n)≤base):
    let R:=fun i=>readMatrix s.memory (s.indices i) n
    From n base importParents ((12*(n*n)+13)+1+((12*(n*n)+13)+1+(12*(n*n)+13))) s
      (imported (contents n base s) (R 91065) (R 91063) (R 91064)):=by
  intro R
  let U:=Function.update (contents n base s) 4 (R 91065)
  obtain ⟨t,g,ex,hg,ct,value,external,idx,reg⟩:=import_matrix 91065 4 s layout (by decide) (room _ (Or.inl rfl))
  have gSetup:Layout n base g:=⟨(idx _ (by decide)).trans layout.dimension,fun i=>(idx _ (by dsimp [key];omega)).trans (layout.pointers i)⟩
  have gS:g.indices 91063=s.indices 91063:=idx _ (by decide)
  have gJ:g.indices 91064=s.indices 91064:=idx _ (by decide)
  have soft:=room 91063 (Or.inr (Or.inl rfl))
  have jump:=room 91064 (Or.inr (Or.inr rfl))
  have matS:=low_matrix s g _ soft external
  have matJ:=low_matrix s g _ jump external
  obtain ⟨u,h,ey,hy,cu,write,keep,idx2,reg2⟩:=import_matrix 91063 5 g gSetup (by decide) (by rwa [gS])
  have hSetup:Layout n base h:=⟨(idx2 _ (by decide)).trans gSetup.dimension,fun i=>(idx2 _ (by dsimp [key];omega)).trans (gSetup.pointers i)⟩
  have hJ:h.indices 91064=s.indices 91064:=(idx2 _ (by decide)).trans gJ
  have keepJ:=low_matrix g h (s.indices 91064) jump keep
  obtain ⟨w,f,ez,hz,cw,wrote,frame,id,re⟩:=import_matrix 91064 6 h hSetup (by decide) (by rwa [hJ])
  have second:=execute_sequence _ _ {g with pc:=0} h f _ _ ey hy ez
  have done:=halted_sequence (moveAt 91063 (key 5)) (moveAt 91064 (key 6)) _ hz
  have all:=execute_sequence _ _ {s with pc:=0} g _ _ _ ex hg second
  refine ⟨_,_,all,halted_sequence _ _ _ done,by omega,?_,?_,?_,?_⟩
  · change contents n base f=_
    rw [wrote,write,value,hJ,gS,keepJ,matJ,matS]
    rfl
  · intro z hz';exact (frame _ hz').trans ((keep _ hz').trans (external _ hz'))
  · intro i hi;exact (id _ hi).trans ((idx2 _ hi).trans (idx _ hi))
  · intro i hi;exact (re _ hi).trans ((reg2 _ hi).trans (reg _ hi))

end NLARootAssemblyBasisFile
end
