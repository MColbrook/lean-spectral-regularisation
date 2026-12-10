module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionRowProgramWork

@[expose] public section

/-! Actual guarded-inverse denominator preparation. Every load precedes
both stores, so the local complex difference identity allows aliasing. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionRowArithmetic
open DeterministicSpectralRegularisation NLASeedTriangularSubstitutionRowProgram

def denominatorResult (s : MachineState) : MachineState :=
  let dr:=s.memory (s.indices 101118)
  let di:=s.memory (s.indices 101119)
  let vr:=s.memory (s.indices 101120)
  let vi:=s.memory (s.indices 101121)
  let rr:=Function.update s.registers 20 dr
  let rr:=Function.update rr 21 di
  let rr:=Function.update rr 22 vr
  let rr:=Function.update rr 23 vi
  let rr:=Function.update rr 24 (vr-dr)
  let rr:=Function.update rr 25 (vi-di)
  let mm:=Function.update s.memory (s.indices 101005) (vr-dr)
  let mm:=Function.update mm (s.indices 101122) (vi-di)
  {s with pc:=8,registers:=rr,memory:=mm}

theorem denominator_execute (s : MachineState) (hp : s.pc=0) :
    execute denominatorProgram 8 s=some (denominatorResult s) ∧
      Halted denominatorProgram (denominatorResult s) ∧ (denominatorResult s).pc=8 := by
  refine ⟨?_,rfl,rfl⟩
  simp [execute,step,denominatorProgram,denominatorResult,hp]

theorem denominator_word (s : MachineState)
    (hD : s.indices 101119=s.indices 101118+1)
    (hV : s.indices 101121=s.indices 101120+1)
    (hI : s.indices 101122=s.indices 101005+1) :
    NLAComplexScalarInverse.complexWord (denominatorResult s).memory (s.indices 101005)=
      NLAComplexScalarInverse.complexWord s.memory (s.indices 101120)-
        NLAComplexScalarInverse.complexWord s.memory (s.indices 101118) := by
  apply Complex.ext <;>
    simp [NLAComplexScalarInverse.complexWord,denominatorResult,hD,hV,hI,
      Function.update_of_ne (by omega : s.indices 101005≠s.indices 101005+1)]

theorem denominator_memory (s : MachineState) (x : ℕ)
    (h0 : x≠s.indices 101005) (h1 : x≠s.indices 101122) :
    (denominatorResult s).memory x=s.memory x := by
  simp [denominatorResult,Function.update_of_ne h0,Function.update_of_ne h1]

theorem denominator_indices (s : MachineState) : (denominatorResult s).indices=s.indices := rfl

theorem denominator_reals (s : MachineState) (i : ℕ) (hi : 26 ≤ i) :
    (denominatorResult s).registers i=s.registers i := by
  simp [denominatorResult,Function.update_of_ne (by omega : i≠20),
    Function.update_of_ne (by omega : i≠21),Function.update_of_ne (by omega : i≠22),
    Function.update_of_ne (by omega : i≠23),Function.update_of_ne (by omega : i≠24),
    Function.update_of_ne (by omega : i≠25)]

end NLASeedTriangularSubstitutionRowArithmetic
end
