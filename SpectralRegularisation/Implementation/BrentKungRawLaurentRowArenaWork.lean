module

public import SpectralRegularisation.Implementation.BrentKungRawLaurentRowRuntimeWork

@[expose] public section

noncomputable section
namespace NLABrentKungRawLaurentRowArena
open NLABrentKungRawLaurentRowProgram

def arenaEnd (radix e B : ℕ) : ℕ := B+(737*radix+104)*(e+1)

theorem workspaceEnd_le_arenaEnd (radix e B : ℕ) (he : 0<e) :
    workspaceEnd radix e B≤arenaEnd radix e B := by
  obtain ⟨hPositive,hP⟩ := NLABrentKungLaurentPreparationRuntime.capacity_bounds e
  have hScaled := Nat.mul_le_mul_left (10+67*radix) hP.le
  have hRow := NLABrentKungLaurentRowRuntime.workspaceEnd_le_linear radix e
    (NLABrentKungLaurentPreparationProgram.capacity e) (localWorkspace radix e B) he rfl
  change workspaceEnd radix e B≤localWorkspace radix e B+(603*radix+80)*e at hRow
  unfold arenaEnd localWorkspace derivativeBase NLABrentKungLaurentPreparationProgram.workspaceEnd
    NLABrentKungLaurentPreparationProgram.reciprocalBase at *
  nlinarith only [hRow,hScaled]

end NLABrentKungRawLaurentRowArena
