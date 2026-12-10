module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantContractDraftWork

@[expose] public section

/-! Bounded executions of the determinant controller's basic blocks. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation

def afterZeroTests (s : MachineState) : MachineState :=
  {s with pc:=if s.registers 4=0 ∧ s.registers 5=0 then 35 else 37}

theorem zeroTests_execute (s : MachineState) (hp : s.pc=33) (hZero : s.registers 0=0) :
    execute determinantProgram (if s.registers 4=0 then 2 else 1) s=some (afterZeroTests s) := by
  by_cases hRe : s.registers 4=0 <;> by_cases hIm : s.registers 5=0 <;>
    simp [execute,step,determinantProgram,hp,hZero,hRe,hIm,afterZeroTests]

theorem zeroTests_complex (s : MachineState) (z : ℂ)
    (hRe : s.registers 4=z.re) (hIm : s.registers 5=z.im) :
    (afterZeroTests s).pc=if z=0 then 35 else 37 := by
  have hz : z=0 ↔ z.re=0 ∧ z.im=0 := by
    constructor
    · intro h;subst z;exact ⟨rfl,rfl⟩
    · rintro ⟨hr,hi⟩;exact Complex.ext hr hi
  simp only [afterZeroTests,hRe,hIm,hz]

def zeroResult (s : MachineState) : MachineState :=
  { s with
    pc := 136
    indices := Function.update (Function.update (Function.update s.indices
      0 (s.indices 42603+s.indices 42600)) 16 (s.indices 42605+s.indices 42600))
      17 (s.indices 42605+s.indices 42607)
    registers := Function.update (Function.update (Function.update
      (Function.update s.registers 2 0) 3 0) 8 0) 9 0 }

theorem singularReturn_execute (s : MachineState) (hp : s.pc=129) :
    execute determinantProgram 7 s=some (zeroResult s) ∧ Halted determinantProgram (zeroResult s) := by
  constructor
  · simp [execute,step,determinantProgram,hp,zeroResult]
  · rfl

theorem singularReturn_value (s : MachineState) :
    (⟨(zeroResult s).registers 8,(zeroResult s).registers 9⟩:ℂ)=0 := by
  apply Complex.ext <;> simp [zeroResult]

theorem singularReturn_frames (s : MachineState) :
    (zeroResult s).memory=s.memory ∧
      (∀ i : ℕ,42700 ≤ i → (zeroResult s).indices i=s.indices i) ∧
      (∀ i : ℕ,32 ≤ i → (zeroResult s).registers i=s.registers i) := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    simp [zeroResult,show i ≠ 0 by omega,show i ≠ 16 by omega,show i ≠ 17 by omega]
  · intro i hi
    simp [zeroResult,show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 8 by omega,show i ≠ 9 by omega]

end NLAExactPivotDeterminantDraft
