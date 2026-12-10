module

public import SpectralRegularisation.Implementation.BrentKungTraceSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungTraceGeometry
open NLAExternalUniformMatrixBackend NLABrentKungPowerFamiliesProgram NLABrentKungPowerFamiliesGeometry

def workspaceEnd (backend : UniformBackend) (radix e B : ℕ) : ℕ :=
  NLABrentKungBlockSetup.workspaceEnd backend (side e) (NLABrentKungPowerFamiliesProgram.workspaceEnd radix e B)

theorem output_span_le_arena (radix e B : ℕ) (he : 0<e) (hSquare : side e*side e≤4*max 1 e) :
    workBase e B+2*(side e*side e)≤NLABrentKungPowerFamiliesProgram.workspaceEnd radix e B := by
  rw [Nat.max_eq_right he] at hSquare
  unfold NLABrentKungPowerFamiliesProgram.workspaceEnd NLABrentKungRawLaurentRowArena.arenaEnd
  nlinarith

theorem left_span_le_arena (radix e B : ℕ) :
    laurentBase e B+2*(side e)*e≤NLABrentKungPowerFamiliesProgram.workspaceEnd radix e B := by
  have hEnd : laurentBase e B+2*(side e)*e=workBase e B := by
    unfold workBase stride
    ring
  rw [hEnd]
  exact workspaceEnd_ge radix e B

theorem right_span_le_arena (radix e B : ℕ) :
    transposeBase e B+2*e*(side e)≤NLABrentKungPowerFamiliesProgram.workspaceEnd radix e B := by
  have hEnd : transposeBase e B+2*e*(side e)=laurentBase e B := rfl
  rw [hEnd]
  exact ((base_chain e B).2.2.2).trans (workspaceEnd_ge radix e B)

theorem family_arena_le_end (backend : UniformBackend) (radix e B : ℕ) :
    NLABrentKungPowerFamiliesProgram.workspaceEnd radix e B≤workspaceEnd backend radix e B := Nat.le_add_right _ _

end NLABrentKungTraceGeometry
