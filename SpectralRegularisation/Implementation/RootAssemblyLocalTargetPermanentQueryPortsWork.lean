module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAllOriginalTargetsWork
public import SpectralRegularisation.Implementation.RootBatchWidenOneMomentSideWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentEmbed
def oppositeBank (side:Bool):List ℕ:=[targetCoefficientsPort (!side),targetGramPort (!side)]
def permanentTargetPorts(side:Bool):List ℕ:=oppositeBank side ++
  [113707,140017,180000,185150,185151,186203,187430,187431,187432,187433,187434,187440,187441,187442,187443,187444,
   187460,187461,187462,187463,187480,187481,190379,192130,192131,192132,192133,192134,192135,
   194000,194001,194002,194003,194004,194005,194006,194007,194010,194011,194012,194013,194014,194015,194016,194017]
theorem permanent_query_ports (side:Bool)(i:ℕ)(h:i∈permanentTargetPorts side):sideAllocationKept side i ∧ traversalIndex side i:=by
  have yes:∀j∈permanentTargetPorts side,sideAllocationKept side j ∧ traversalIndex side j:=by cases side <;>decide +kernel
  exact yes i h
theorem permanent_query_reals (i:ℕ)(h:i∈[106180,187464,187465,187466]):traversalReal i:=by
  have yes:∀j∈[106180,187464,187465,187466],traversalReal j:=by decide +kernel
  exact yes i h
end NLARootBatch.LocalTarget
end
