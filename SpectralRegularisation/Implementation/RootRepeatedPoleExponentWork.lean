module

public import SpectralRegularisation.Implementation.RootRepeatedReferenceGapWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open NLARootLocalStagePotential

def repeatedBasisBits (n L g : ℕ) := L+1+g*(2*n)
def repeatedFloorBits (n L g : ℕ) := 5*L+2*repeatedBasisBits n L g+9

theorem repeated_pole_margin (n L : ℕ) (hn : 2≤n) (hL : 1≤L) :
    let g:=L*(n*(n-1))+4+2*(n*(n-1))
    (42+5*L)+2*repeatedFloorBits n L g+g*(n-1)+2*(n-1)≤(256*n*L)^8 :=by
  obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le hn
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le hL
  dsimp only [repeatedFloorBits,repeatedBasisBits]
  rw [show 2+a-1=1+a by omega]
  ring_nf
  omega
end NLARootIndividualReference
end
