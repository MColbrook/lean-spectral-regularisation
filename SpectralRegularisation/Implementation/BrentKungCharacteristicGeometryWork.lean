module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungCharacteristicGeometry
open NLAExternalUniformMatrixBackend NLABrentKungCharacteristicSetup

theorem trace_span_before_integral (backend : UniformBackend) (radix e B : ℕ) (he : 0<e)
    (hStrict : e<NLABrentKungPowerFamiliesProgram.side e*NLABrentKungPowerFamiliesProgram.side e)
    (hUpper : NLABrentKungPowerFamiliesProgram.side e*NLABrentKungPowerFamiliesProgram.side e≤4*max 1 e) :
    traceBase e B+2*(e+1) ≤ integratedBase backend radix e B := by
  have hOutput := NLABrentKungTraceGeometry.output_span_le_arena radix e B he hUpper
  have hArena := NLABrentKungTraceGeometry.family_arena_le_end backend radix e B
  dsimp only [traceBase,integratedBase]
  omega

theorem bases_ordered (backend : UniformBackend) (radix e B : ℕ) :
    B ≤ integratedBase backend radix e B ∧ integratedBase backend radix e B ≤ reciprocalBase backend radix e B ∧
      reciprocalBase backend radix e B ≤ expArena backend radix e B ∧
      expArena backend radix e B ≤ workspaceEnd backend radix e B := by
  have hBase := NLABrentKungPowerFamiliesGeometry.workBase_ge e B
  have hFamily := NLABrentKungPowerFamiliesGeometry.workspaceEnd_ge radix e B
  have hTrace := NLABrentKungTraceGeometry.family_arena_le_end backend radix e B
  constructor
  · exact hBase.trans (hFamily.trans hTrace)
  · refine ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,?_⟩
    exact Nat.le_add_right _ _

theorem integration_end (backend : UniformBackend) (radix e B : ℕ) :
    integratedBase backend radix e B+2*(e+1)=reciprocalBase backend radix e B := rfl

theorem reciprocal_end (backend : UniformBackend) (radix e B : ℕ) :
    reciprocalBase backend radix e B+2*(e+1)=expArena backend radix e B := rfl

end NLABrentKungCharacteristicGeometry
