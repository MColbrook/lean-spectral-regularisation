module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterInvariantWork

@[expose] public section

/-! The ghost data invariant intentionally ignores the program counter. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterPc
open DeterministicSpectralRegularisation Polynomial
open NLAPolynomialFullGcdOuterInvariant

theorem invariant_with_pc {originalF originalG f g : Polynomial ℂ} {size cut : ℕ}
    {s : MachineState} (h : LoopInvariant originalF originalG size cut f g s) (pc : ℕ) :
    LoopInvariant originalF originalG size cut f g {s with pc:=pc} := by
  rcases h with ⟨a,b,c,d,e,f1,g1,h1,i,j,k,l,m,n,o,p,q,r,s1,t,u,v,w⟩
  exact ⟨a,b,c,d,e,f1,g1,h1,i,j,k,l,m,n,o,p,q,r,s1,t,u,v,w⟩

theorem invariant_relocate {originalF originalG f g : Polynomial ℂ} {size cut : ℕ}
    {s : MachineState} (h : LoopInvariant originalF originalG size cut f g s) (offset : ℕ) :
    LoopInvariant originalF originalG size cut f g (relocateState offset s) := by
  exact invariant_with_pc h (offset+s.pc)

end NLAPolynomialFullGcdOuterPc
end
