module

public import SpectralRegularisation.Implementation.RootBatchRadialStepOnStoredTrialWork
public import SpectralRegularisation.Implementation.RootAssemblyLoggedBatchMotionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference NLARootBatch.Gather
open scoped Matrix.Norms.L2Operator
theorem nominal_frob_from_signed_pass (p:Parameters)(X:CMatrix p.n)(a:MachineState)
    (lu:‖nominalLeft (inputTerm p.n a)-termLeft X (inputTerm p.n a)‖≤signEps p.n p.L)
    (un:‖termLeft X (inputTerm p.n a)‖≤1)(vn:‖nominalRight (inputTerm p.n a)‖≤1/2):frob (nominalDirection p.n a)≤1:=by
  let U:=nominalLeft (inputTerm p.n a)
  let V:=nominalRight (inputTerm p.n a)
  let A:=termLeft X (inputTerm p.n a)
  have diff:‖U‖-‖A‖≤‖U-A‖:=norm_sub_norm_le _ _
  have eps:signEps p.n p.L≤1/2:=(signEps_scale p.n p.L (by have:=p.order;omega)).2
  have Ucap:‖U‖≤2:=by change ‖U-A‖≤_ at lu;change ‖A‖≤1 at un;linarith only [lu,diff,un,eps]
  change frob (outerProduct (fun i=>U i) (fun i=>V i))≤1
  rw [frob_outer]
  exact (mul_le_mul Ucap vn (norm_nonneg _) (by norm_num)).trans (by norm_num)
end NLARootBatch.Log.Pack
end
