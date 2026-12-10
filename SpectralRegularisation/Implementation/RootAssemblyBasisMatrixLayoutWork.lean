module


public import SpectralRegularisation.Implementation.RootAssemblySpectrumLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootAssemblyPrivateReturn

def basisBase (n d child:ℕ):=NLARootAssemblySpectrumWrite.base n d child+2*n
def basisArgs:List Assignment:=[
  .literal 150130 2,.literal 150131 4,.literal 150132 6,
  .mul 150133 114013 114013,.mul 150133 150132 150133,.mul 150134 150130 114013,.add 150133 150133 150134,
  .add 150133 150100 150133,.mul 150134 150082 150082,.mul 150135 150131 150134,.add 150136 150133 150135,
  .mul 150135 150130 150082,.add 150136 150136 150135,.mul 150135 150130 150134,.add 150137 150136 150135]

theorem basis_args (s:MachineState):
    let n:=s.indices 150082
    let a:=basisBase n (s.indices 114013) (s.indices 150100)
    let g:=run basisArgs {s with pc:=0}
    g.indices 150136=a ∧ g.indices 150137=a+2*(n*n) ∧
    (∀ i,i<150130 ∨ 150137 < i → g.indices i=s.indices i):=by
  intro n a g
  refine ⟨?_,?_,?_⟩
  · simp [g,a,n,basisBase,NLARootAssemblySpectrumWrite.base,words,basisArgs,run,applyAssignment,destination,value]
  · simp [g,a,n,basisBase,NLARootAssemblySpectrumWrite.base,words,basisArgs,run,applyAssignment,destination,value]
  · intro j hj;apply run_index_outside;simp [basisArgs,destination];omega

end NLARootAssemblyBasisWrite
end
