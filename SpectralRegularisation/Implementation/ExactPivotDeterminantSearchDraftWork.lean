module

public import SpectralRegularisation.Implementation.ExactPivotDeterminantControlDraftWork

@[expose] public section

/-! Literal pivot-search load and advance leaves. -/
noncomputable section
set_option autoImplicit false
namespace NLAExactPivotDeterminantDraft
open DeterministicSpectralRegularisation NLAPolynomialDegree

def searchAddress (s : MachineState) : ℕ :=
  (s.indices 42621*s.indices 42603+s.indices 42620)*s.indices 42602+s.indices 42605

def loadedPivot (s : MachineState) : MachineState :=
  { s with
    pc := 33
    indices := Function.update (Function.update s.indices 42630 (searchAddress s))
      42631 (searchAddress s+s.indices 42601)
    registers := Function.update (Function.update s.registers
      4 (s.memory (searchAddress s))) 5 (s.memory (searchAddress s+s.indices 42601)) }

theorem search_load_execute (s : MachineState) (hp : s.pc=26) :
    execute determinantProgram 7 s=some (loadedPivot s) := by
  simp [execute,step,determinantProgram,hp,searchAddress,loadedPivot]

theorem search_load_value (s : MachineState) (k p j arena : ℕ)
    (hK : s.indices 42603=k) (hP : s.indices 42621=p)
    (hJ : s.indices 42620=j) (hA : s.indices 42605=arena)
    (hOne : s.indices 42601=1) (hTwo : s.indices 42602=2) :
    (⟨(loadedPivot s).registers 4,(loadedPivot s).registers 5⟩:ℂ)=
      readComplex s.memory arena (p*k+j) := by
  have hAddress : searchAddress s=arena+2*(p*k+j) := by
    simp only [searchAddress,hK,hP,hJ,hA,hTwo]
    ring
  apply Complex.ext <;> simp [loadedPivot,readComplex,hAddress,hOne]

def advancedSearch (s : MachineState) : MachineState :=
  { s with
    pc := 25
    indices := Function.update s.indices 42621 (s.indices 42621+s.indices 42601) }

theorem search_advance_execute (s : MachineState) (hp : s.pc=35) :
    execute determinantProgram 2 s=some (advancedSearch s) := by
  simp [execute,step,determinantProgram,hp,advancedSearch]

theorem search_zero_branch (s : MachineState) (hp : s.pc=26)
    (hZero : s.registers 0=0)
    (hz : (⟨(loadedPivot s).registers 4,(loadedPivot s).registers 5⟩:ℂ)=0) :
    execute determinantProgram 11 s=
      some (advancedSearch (afterZeroTests (loadedPivot s))) ∧
      (advancedSearch (afterZeroTests (loadedPivot s))).pc=25 := by
  have hRe : (loadedPivot s).registers 4=0 := congrArg Complex.re hz
  have hIm : (loadedPivot s).registers 5=0 := congrArg Complex.im hz
  have hTests : execute determinantProgram 2 (loadedPivot s)=some (afterZeroTests (loadedPivot s)) := by
    simpa only [hRe,ite_true] using zeroTests_execute (loadedPivot s) rfl
      (by simpa [loadedPivot] using hZero)
  have hPc : (afterZeroTests (loadedPivot s)).pc=35 := by simp [afterZeroTests,hRe,hIm]
  constructor
  · rw [show 11=7+(2+2) from rfl,execute_add,search_load_execute s hp,Option.bind_some,
      execute_add,hTests,Option.bind_some]
    exact search_advance_execute _ hPc
  · rfl

theorem search_nonzero_branch (s : MachineState) (hp : s.pc=26)
    (hZero : s.registers 0=0)
    (hz : (⟨(loadedPivot s).registers 4,(loadedPivot s).registers 5⟩:ℂ) ≠ 0) :
    ∃ ticks,execute determinantProgram ticks s=some (afterZeroTests (loadedPivot s)) ∧
      ticks ≤ 9 ∧ (afterZeroTests (loadedPivot s)).pc=37 := by
  let tests : ℕ:=if (loadedPivot s).registers 4=0 then 2 else 1
  have he:=zeroTests_execute (loadedPivot s) rfl (by simpa [loadedPivot] using hZero)
  refine ⟨7+tests,?_,by dsimp [tests];split_ifs <;> omega,?_⟩
  · rw [execute_add,search_load_execute s hp,Option.bind_some]
    exact he
  · rw [zeroTests_complex (loadedPivot s)
      (⟨(loadedPivot s).registers 4,(loadedPivot s).registers 5⟩:ℂ) rfl rfl,if_neg hz]

end NLAExactPivotDeterminantDraft
