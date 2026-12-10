module


public import SpectralRegularisation.Implementation.RootAssemblyBasisInputFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyPrepareChildBasisWork
public import SpectralRegularisation.Implementation.RootAssemblyPrepareRetainedBasisWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLARootAssemblyBasisWrite NLARootAssemblyPaddedBasis NLAMatrixMemoryRefinement

theorem retained_input {m d n base:ℕ} (a b:Cell) (s:MachineState) (layout:Layout n base s)
    (child:s.indices 114013=d) (size:m+d=n) (later:a<b)
    (q:Fin m ⊕ Fin d ≃ Fin n) (low:∀ i:Fin m,(q (.inl i)).val=i.val) (high:∀ i:Fin d,(q (.inr i)).val=m+i.val):
    InputFrom n base (prepareRetained (key a) (key b)) (8*(n*n)+m*(12*m+16)+57) s
      (Function.update (contents n base s) b (leading q (contents n base s a))):=by
  have sep:=slot_room base n a.val b.val later
  have bound:m*(2*n)≤2*(n*n):=by
    have hh:=Nat.mul_le_mul_right (2*n) (show m≤n by omega)
    rw [show n*(2*n)=2*(n*n) by ring] at hh
    exact hh
  have room:s.indices (key a)+m*(2*n)≤s.indices (key b):=by
    rw [layout.pointers,layout.pointers];omega
  obtain ⟨t,f,ex,hf,time,mat,frame,idx,reg⟩:=prepare_retained (key a) (key b) s
    (by dsimp [key];omega) (by dsimp [key];omega) layout.dimension child size q low high room
  simp only [layout.pointers] at mat frame
  obtain ⟨file,external⟩:=one_write s f b _ mat frame
  exact ⟨_,_,ex,hf,time,file,external,fun i hi out=>idx i (by omega) out,fun i hi=>reg i (by omega)⟩

theorem child_input {m d n base:ℕ} (inverse:Bool) (b:Cell) (s:MachineState) (layout:Layout n base s)
    (child:s.indices 114013=d) (size:m+d=n)
    (q:Fin m ⊕ Fin d ≃ Fin n) (low:∀ i:Fin m,(q (.inl i)).val=i.val) (high:∀ i:Fin d,(q (.inr i)).val=m+i.val)
    (space:childBasisAddress inverse d (s.indices 150100)+d*(2*d)≤base):
    InputFrom n base (prepareChild inverse (key b)) (8*(n*n)+d*(12*d+16)+63) s
      (Function.update (contents n base s) b (trailing q (readMatrix s.memory (childBasisAddress inverse d (s.indices 150100)) d))):=by
  have later:base≤s.indices (key b):=by rw [layout.pointers];simp [slot]
  obtain ⟨t,f,ex,hf,time,mat,frame,idx,reg⟩:=prepare_child inverse (key b) s
    (by dsimp [key];omega) layout.dimension child size q low high (space.trans later)
  simp only [layout.pointers] at mat frame
  obtain ⟨file,external⟩:=one_write s f b _ mat frame
  exact ⟨_,_,ex,hf,time,file,external,fun i hi out=>idx i (by omega) out,fun i hi=>reg i (by omega)⟩

end NLARootAssemblyBasisFile
end
