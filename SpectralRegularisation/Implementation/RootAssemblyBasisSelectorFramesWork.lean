module


public import SpectralRegularisation.Implementation.RootAssemblyLiteralBasisProductsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation NLARootAssemblyPrivateArena NLARootAssemblySpectrumWrite NLARootAssemblyBasisWrite

/-- Writing the parent spectrum retains the original selector cutoff. -/
theorem spectrum_preserves_cutoff (s f:MachineState) (t:ℕ)
    (ex:execute (instructions 0 0 writeSpectrum) t {s with pc:=0}=some f):
    f.registers (bank 0 114001)=s.registers (bank 0 114001):=by
  exact NLARealRegisterFrames.execute_keeps_large_reals (instructions 0 0 writeSpectrum) (bank 0 114001)
    _ {s with pc:=0} f (by unfold NLARealRegisterFrames.programRealWritesBelow;decide) ex _ (le_refl _)

/-- The two original basis products leave the source score-table pointer
and the stored parent dimension unchanged. -/
theorem basis_selector_indices (s f:MachineState) (t:ℕ)
    (ex:execute (instructions 0 0 bothBases) t {s with pc:=0}=some f):
    f.indices (bank 0 114011)=s.indices (bank 0 114011) ∧ f.indices (bank 0 150082)=s.indices (bank 0 150082):=by
  constructor <;> apply execute_keeps_index (instructions 0 0 bothBases) _ _ {s with pc:=0} f _ ex <;>
    unfold programKeepsIndex <;> decide

end NLARootAssemblyGridOrigin
end
