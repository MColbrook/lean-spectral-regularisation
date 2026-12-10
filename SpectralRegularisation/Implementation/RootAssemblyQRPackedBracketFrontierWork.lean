module

public import SpectralRegularisation.Implementation.RootAssemblyQRPackedNormBracketWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation

/-- The existing counted bisection uses low integer scratch, but leaves
the actual allocation frontier untouched throughout the packed norm scan. -/
theorem packed_bracket_frontier {t:ℕ} {s f:MachineState} (run:execute packedNormBracket t s=some f):
    f.indices 31=s.indices 31:=by
  exact execute_keeps_index packedNormBracket 31 t s f (by rfl) run
end NLARootMixedQR
end
