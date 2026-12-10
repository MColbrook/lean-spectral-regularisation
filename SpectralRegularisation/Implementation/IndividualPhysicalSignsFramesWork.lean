module

public import SpectralRegularisation.Implementation.IndividualPhysicalSignsSourceProgramWork

@[expose] public section

/-! Corrected static REAL frame. The source writes REAL112, keeps REAL89,
and preserves every REAL register >=113. The rejected >=89 bound is archived. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualPhysicalSigns
open DeterministicSpectralRegularisation

theorem source_real_writes : NLARealRegisterFrames.programRealWritesBelow sourceProgram 113 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide +kernel

theorem translated_real_writes : NLARealRegisterFrames.programRealWritesBelow translatedProgram 113 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide +kernel

theorem source_keeps_delta89 : NLARealRegisterFrames.programKeepsReal sourceProgram 89 := by
  unfold NLARealRegisterFrames.programKeepsReal
  decide +kernel

theorem translated_keeps_delta89 : NLARealRegisterFrames.programKeepsReal translatedProgram 89 := by
  unfold NLARealRegisterFrames.programKeepsReal
  decide +kernel

theorem source_writes112 : sourceProgram.any
    (fun instruction=>decide (NLARealRegisterFrames.registerDestination instruction=some 112))=true := by
  decide +kernel

theorem translated_real_frame (ticks : ℕ) (initial final : MachineState)
    (he : execute translatedProgram ticks initial=some final) :
    ∀ r,113 ≤ r ∨ r=89 → final.registers r=initial.registers r := by
  intro r hr
  rcases hr with hr|rfl
  · exact NLARealRegisterFrames.execute_keeps_large_reals translatedProgram 113 ticks initial final
      translated_real_writes he r hr
  · exact NLARealRegisterFrames.execute_keeps_real translatedProgram 89 ticks initial final
      translated_keeps_delta89 he

end NLAIndividualPhysicalSigns
end
