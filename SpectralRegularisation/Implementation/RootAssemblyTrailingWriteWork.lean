module


public import SpectralRegularisation.Implementation.RootAssemblyTrailingScaleWork
public import SpectralRegularisation.Implementation.RootAssemblyDiagonalWordAddressWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyShiftWrite
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

theorem write_trailing (s:MachineState) (n d:ℕ) (nn:s.indices 150082=n) (dn:s.indices 114013=d)
    (le:d≤n) (sep:startWord n d (s.indices 91065)+2*n*d≤s.indices 150100) :
    let a:=startWord n d (s.indices 91065)
    ∃ t f,execute writeTrailing t {s with pc:=0}=some f ∧ Halted writeTrailing f ∧
      t≤18*d*d+15*d+35 ∧
      (∀ r,r<d → ∀ c,c<d → ∀ b,b<2 → f.memory (a+word n r c b)=
       s.memory (a+word n r c b)+2*s.memory (s.indices 150100+word d r c b)+
         (if r=c then (if b=0 then s.registers 8 else s.registers 13) else 0)) ∧
      ∀ j,(∀ r,r<d → j<a+2*n*r ∨ a+2*n*r+2*d≤j) → f.memory j=s.memory j := by
  intro a
  obtain ⟨u,g,eg,hg,cu,sc⟩:=scale_ready s n d nn dn le sep
  have st:2≤g.indices 115:=by rw [sc.stride];omega
  obtain ⟨f,ef,hf,_,_,re,im,frame⟩:=diagonal_write g st
  have both:=execute_sequence shiftReady diagonalShift {s with pc:=0} g f _ _ eg hg ef
  refine ⟨_,_,both,halted_sequence _ _ _ hf,?_,?_,?_⟩
  · rw [sc.dim];omega
  · intro r hr c hc b hb
    change f.memory (a+word n r c b)=_
    have old:g.memory (a+word n r c b)=s.memory (a+word n r c b)+2*s.memory (s.indices 150100+word d r c b):=by
      have tmp:=sc.words r hr (2*c+b) (by omega)
      simpa only [word,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using tmp
    by_cases same:r=c
    · subst c
      rw [if_pos rfl]
      rcases (by omega : b=0 ∨ b=1) with rfl|rfl
      · have tmp:=re r (sc.dim ▸ hr)
        rw [sc.addr,sc.stride,sc.realShift] at tmp
        have atW:a+r*(2*(n+1))=a+word n r r 0:=by rw [←diag_word];simp
        change f.memory (a+r*(2*(n+1)))=g.memory (a+r*(2*(n+1)))+s.registers 8 at tmp
        rwa [atW,old] at tmp
      · have tmp:=im r (sc.dim ▸ hr)
        rw [sc.addr,sc.stride,sc.imagShift] at tmp
        have atW:a+r*(2*(n+1))+1=a+word n r r 1:=by rw [Nat.add_assoc,diag_word]
        change f.memory (a+r*(2*(n+1))+1)=g.memory (a+r*(2*(n+1))+1)+s.registers 13 at tmp
        rwa [atW,old] at tmp
    · rw [if_neg same,add_zero]
      have cond:=diagonal_off (a:=a) le hr hc same b hb
      have f0:=frame (a+word n r c b) (by simpa only [sc.dim,sc.addr,sc.stride] using cond)
      exact f0.trans old
  · intro j outside
    change f.memory j = s.memory j
    apply Eq.trans (frame j ?_) (sc.frame j outside)
    intro i hi
    rw [sc.dim] at hi
    rw [sc.addr,sc.stride]
    have lower:i*(2*(n+1))=2*n*i+2*i:=by ring
    change j≠a+i*(2*(n+1)) ∧ j≠a+i*(2*(n+1))+1
    rw [lower]
    rcases outside i hi with lo|up <;> omega

end NLARootAssemblyShiftWrite
end
