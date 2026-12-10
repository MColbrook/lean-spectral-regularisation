module

public import SpectralRegularisation.Implementation.RootBatchQRSignPhaseWordsFromGainWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLABalancedRecoveryStageSequence
theorem SignPhaseWords.relocate {p:Parameters} {X W:CMatrix p.n} {f sig:MachineState} {raw nom:Bool→ℕ}
    (h:SignPhaseWords p X W f sig raw nom) (b:ℕ):SignPhaseWords p X W (relocateState b f) sig raw nom:=
  ⟨h.raw_v,h.scale_v,h.u,h.v,⟨h.span.a,h.span.b,h.span.u,h.span.v⟩,h.left_error,h.right_error,h.left_size,h.right_size,
   fun T hT=>⟨(h.apart T hT).actualA,(h.apart T hT).actualB,(h.apart T hT).nominalU,(h.apart T hT).nominalV⟩⟩
end NLARootBatch.Packed
end
