module

public import SpectralRegularisation.Implementation.RootOldPoleScaleInputsWork
public import SpectralRegularisation.Implementation.RootOldPoleFrobeniusScanWork
public import SpectralRegularisation.Implementation.RootOldPoleFrobeniusMeaningWork
public import SpectralRegularisation.Implementation.RootOldPoleFieldScaleProgramWork

@[expose] public section

/-! The two actual Frobenius scans and both guarded field-scale divisions
form one fixed ordinary program. Its only input promise is positive raw
dimension. All sums, denominators and scalars are derived from physical
source words at the retained normalized-basis pointers. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleScaleExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLARootOldPoleScaleInputs NLARootOldPoleFrobeniusScan
  NLARootOldPoleFrobeniusMeaning NLARootOldPoleFrobenius NLARootOldPoleFieldScaleProgram

def sources : List Program := [program saveAssignments,scanProgram 106100,
  program switchAssignments,scanProgram 106101,fieldScaleProgram]

def size : ℕ := (sources.map List.length).sum

def scaleProgram : Program := chainCode sources 0 size ++ [.halt]

def rightBasis (s : MachineState) : CMatrix (s.indices 0) :=
  readMatrix s.memory (s.indices 91088) (s.indices 0)

def leftBasis (s : MachineState) : CMatrix (s.indices 0) :=
  readMatrix s.memory (s.indices 91089) (s.indices 0)

structure Result (initial final : MachineState) : Prop where
  right_squared : final.registers 106100=frobeniusSquared (rightBasis initial)
  left_squared : final.registers 106101=frobeniusSquared (leftBasis initial)
  right_scale : final.registers 106102=fieldScale (rightBasis initial)
  left_scale : final.registers 106103=fieldScale (leftBasis initial)
  memory : final.memory=initial.memory
  indices : ∀ i,(i < 59000 ∨ 59106 ≤ i) → (i < 106000 ∨ 107000 ≤ i) →
    final.indices i=initial.indices i
  reals : ∀ i,67 ≤ i → (i < 106100 ∨ 106114 ≤ i) → final.registers i=initial.registers i

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted scaleProgram s := by
  have h := instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,scaleProgram,hp,size] using h

theorem scaleProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hn : 1 ≤ initial.indices 0) :
    ∃ final,execute scaleProgram (48+20*(initial.indices 0*initial.indices 0)) initial=some final ∧
      Halted scaleProgram final ∧ final.pc=size ∧ Result initial final := by
  let n := initial.indices 0
  let saved := run saveAssignments {initial with pc:=0}
  have hSave := program_correct saveAssignments {initial with pc:=0} rfl
  obtain ⟨hN,hX,hY,hZero⟩ := save_values {initial with pc:=0}
  obtain ⟨first,hRunFirst,hHaltFirst,hPcFirst,hFirst⟩ :=
    scanProgram_correct n (initial.indices 91088) 106100 {saved with pc:=0} rfl hN hX
  have hFirstMemory : first.memory=initial.memory :=
    hFirst.memory.trans (run_memory saveAssignments {initial with pc:=0})
  have hFirstCount : first.indices 106000=n :=
    (hFirst.indices 106000 (Or.inr (by decide))).trans hN
  have hFirstY : first.indices 106002=initial.indices 91089 :=
    (hFirst.indices 106002 (Or.inr (by decide))).trans hY
  have hFirstZero : first.indices 106090=0 :=
    (hFirst.indices 106090 (Or.inr (by decide))).trans hZero
  have hFirstSquared : first.registers 106100=frobeniusSquared (rightBasis initial) := by
    rw [hFirst.sum,run_memory]
    exact value_eq_frobenius n (initial.indices 91088) initial.memory
  let switched := run switchAssignments {first with pc:=0}
  have hSwitch := program_correct switchAssignments {first with pc:=0} rfl
  have hSwitchedCount : switched.indices 106000=n :=
    (switch_frame {first with pc:=0} 106000 (by decide)).trans hFirstCount
  have hSwitchedSource : switched.indices 106001=initial.indices 91089 :=
    (switch_source {first with pc:=0} hFirstZero).trans hFirstY
  obtain ⟨second,hRunSecond,hHaltSecond,hPcSecond,hSecond⟩ :=
    scanProgram_correct n (initial.indices 91089) 106101 {switched with pc:=0} rfl
      hSwitchedCount hSwitchedSource
  have hSecondCount : second.indices 106000=n :=
    (hSecond.indices 106000 (Or.inr (by decide))).trans hSwitchedCount
  have hSecondRight : second.registers 106100=frobeniusSquared (rightBasis initial) := by
    rw [hSecond.reals 106100 (by decide) (by decide),run_reals]
    exact hFirstSquared
  have hSecondLeft : second.registers 106101=frobeniusSquared (leftBasis initial) := by
    rw [hSecond.sum,run_memory,hFirstMemory]
    exact value_eq_frobenius n (initial.indices 91089) initial.memory
  have hNonnegativeRight : 0 ≤ second.registers 106100 := by
    rw [hSecondRight]
    exact frobeniusSquared_nonneg _
  have hNonnegativeLeft : 0 ≤ second.registers 106101 := by
    rw [hSecondLeft]
    exact frobeniusSquared_nonneg _
  let done := computed {second with pc:=0}
  have hScales := fieldScaleProgram_correct {second with pc:=0} rfl
    (by rw [hSecondCount];exact hn) hNonnegativeRight hNonnegativeLeft
  have hPhysical := computed_physical_scales (rightBasis initial) (leftBasis initial)
    {second with pc:=0} hSecondCount hSecondRight hSecondLeft
  have hTrace : ChainExecution sources initial
      (4+1+(15+10*(n*n)+1+(1+1+(15+10*(n*n)+1+(8+1+0))))) done :=
    .cons _ _ initial saved done 4 _ hSave.1 hSave.2.1
      (.cons _ _ saved first done (15+10*(n*n)) _ hRunFirst hHaltFirst
        (.cons _ _ first switched done 1 _ hSwitch.1 hSwitch.2.1
          (.cons _ _ switched second done (15+10*(n*n)) _ hRunSecond hHaltSecond
            (.cons _ _ second done done 8 0 hScales.1 hScales.2 (.nil done)))))
  have hRun := NLARootChargedChainEndpoint.chain_executes sources size
    (by change (_::_)≠[];intro h;cases h) initial done _ hp hTrace
  let final : MachineState := {done with pc:=size}
  have hResult : Result initial final := by
    refine ⟨?_,?_,hPhysical.1,hPhysical.2,?_,?_,?_⟩
    · exact ((computed_frame {second with pc:=0}).2.2 106100 (by decide)).trans hSecondRight
    · exact ((computed_frame {second with pc:=0}).2.2 106101 (by decide)).trans hSecondLeft
    · exact hSecond.memory.trans ((run_memory switchAssignments {first with pc:=0}).trans hFirstMemory)
    · intro i hi hOutside
      exact (hSecond.indices i hi).trans
        ((switch_frame {first with pc:=0} i (by omega)).trans
          ((hFirst.indices i hi).trans (save_frame {initial with pc:=0} i hOutside)))
    · intro i hi hOutside
      have hNotChanged : i∉changedReals := by
        simp only [changedReals,Finset.mem_insert,Finset.mem_singleton,not_or]
        omega
      change (computed {second with pc:=0}).registers i=initial.registers i
      rw [(computed_frame {second with pc:=0}).2.2 i hNotChanged,
        hSecond.reals i hi (by omega),run_reals,hFirst.reals i hi (by omega),run_reals]
  refine ⟨final,?_,program_halted final rfl,rfl,hResult⟩
  change execute (chainCode sources 0 size ++ [.halt]) _ initial=some {done with pc:=size}
  convert hRun using 1 <;> dsimp only [n] <;> ring

end NLARootOldPoleScaleExecution
end
