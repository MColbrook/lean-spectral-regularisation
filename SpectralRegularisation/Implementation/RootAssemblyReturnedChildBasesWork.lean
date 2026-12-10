module


public import SpectralRegularisation.Implementation.RootAssemblyParentReturnedErrorWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootAssemblyPrivateArena NLARootAssemblyPrivateReturn NLAMatrixMemoryRefinement

/-- Both parent operands are the two basis fields of the exact parked
child packet, including the offset of its full perturbation and spectrum. -/
theorem packet_bases (base d:ℕ) (f:MachineState):
    let v:=viewpoint base f
    let child:=v.indices 150100
    readMatrix v.memory (child+2*(d*d)+2*d) d=(response 0 base d f).eigenbasis ∧
    readMatrix v.memory (child+4*(d*d)+2*d) d=(response 0 base d f).inverseEigenbasis:=by
  intro v child
  constructor <;> ext i j <;> rw [NLARootSeedDualRowsMeaning.readMatrix_entry] <;>
    simp [v,child,viewpoint,response,decodeOutput,NLAPolynomialDegree.readComplex,readComplex,
      Nat.add_assoc,Nat.mul_assoc]

end NLARootAssemblyGridOrigin
end
