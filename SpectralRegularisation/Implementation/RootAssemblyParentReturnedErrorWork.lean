module


public import SpectralRegularisation.Implementation.RootAssemblyParentReturnAccessWork
public import SpectralRegularisation.Implementation.RootAssemblyGridShiftedBlockWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootAssemblyPrivateArena NLARootAssemblyPrivateReturn
 NLAMatrixMemoryRefinement NLARootAssemblyChildReceiver

theorem packet_error (base d:ℕ) (f:MachineState) :
    readMatrix (viewpoint base f).memory ((viewpoint base f).indices 150100) d=(response 0 base d f).perturbation:=by
  ext i j
  rw [NLARootSeedDualRowsMeaning.readMatrix_entry]
  simp [viewpoint,response,decodeOutput,NLAPolynomialDegree.readComplex,readComplex,Nat.add_assoc,Nat.mul_assoc]

theorem doubled_child {n m:ℕ} (p:MachineState) (o:Output (n-m)) (z:ℂ):
    trailingBlock n m p+(2:ℂ) • o.perturbation+z • 1=newBlock n m p o z:=by
  unfold newBlock
  change _=(2:ℂ) • ((1/2:ℂ) • trailingBlock n m p+o.perturbation)+_
  rw [smul_add,smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul]

end NLARootAssemblyGridOrigin
end
