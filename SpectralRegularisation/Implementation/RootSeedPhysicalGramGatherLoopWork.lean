module

public import SpectralRegularisation.Implementation.RootSeedPhysicalGramGatherDataWork

@[expose] public section

/-! Executed column gathering within the single physical GS program.
No supplied trace or column table is a premise. Both contiguous copies
are read from the actual original row-major matrix memory. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramGatherLoop
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram
  NLARootSeedPhysicalGramState NLARootSeedPhysicalGramParameters
  NLARootSeedPhysicalGramControl NLARootSeedPhysicalGramGatherData

structure Result (n source output reference residual frontier j : ℕ)
    (initial final : MachineState) : Prop
    extends Parameters n source output reference residual frontier final where
  words : ∀ a,a < n →
    final.memory (reference+2*a) = initial.memory (source+2*(a*n+j)) ∧
    final.memory (reference+2*a+1) = initial.memory (source+2*(a*n+j)+1) ∧
    final.memory (residual+2*a) = initial.memory (source+2*(a*n+j)) ∧
    final.memory (residual+2*a+1) = initial.memory (source+2*(a*n+j)+1)
  memory : ∀ a,a < reference ∨ frontier ≤ a → final.memory a = initial.memory a
  indices : ∀ i,i < 92020 ∨ 92024 ≤ i → final.indices i = initial.indices i
  reals : ∀ i,200 ≤ i → final.registers i = initial.registers i

theorem loop_remaining (remaining k n source output reference residual frontier j : ℕ)
    (initial s : MachineState)
    (h : Invariant n source output reference residual frontier j k initial s)
    (hCount : k+remaining = n) (hj : j < n) :
    ∃ final,execute gramProgram (16*remaining+1) s = some final ∧
      final.pc = address 5 ∧ Result n source output reference residual frontier j initial final := by
  induction remaining generalizing k s with
  | zero =>
    have hk : k=n := by omega
    let final : MachineState := {s with pc:=address 5}
    refine ⟨final,?_,rfl,?_⟩
    · simpa [h.counter,h.count,hk] using column_guard s h.pc
    · refine ⟨h.toParameters.pc_transfer _,?_,?_,?_,?_⟩
      · simpa only [hk] using h.words
      · exact h.memory
      · exact h.indices
      · exact h.reals
  | succ remaining ih =>
    have hk : k<n := by omega
    let entered : MachineState := {s with pc:=address 4}
    have hg : execute gramProgram 1 s = some entered := by
      simpa [entered,h.counter,h.count,hk] using column_guard s h.pc
    have hr := columnRound_execution {entered with pc:=0} rfl h.one
    have hc := execute_call 4 3 columnRound (by decide) rfl entered
      (columnRoundState entered) rfl 14 hr.1 hr.2
    have hi := round_invariant _ _ _ _ _ _ _ _ initial s h hk hj
    rcases ih (k+1) (callResult 4 3 (columnRoundState entered)) hi (by omega) with
      ⟨final,he,hpc,hw⟩
    refine ⟨final,?_,hpc,hw⟩
    have hgc := NLAScalarTrialSelector.execute_trans gramProgram 1 15 s entered
      (callResult 4 3 (columnRoundState entered)) hg hc
    have hall := NLAScalarTrialSelector.execute_trans gramProgram 16 (16*remaining+1) s
      (callResult 4 3 (columnRoundState entered)) final hgc he
    have ht : 16+(16*remaining+1) = 16*(remaining+1)+1 := by omega
    rw [ht] at hall
    exact hall

theorem column_gather_correct (n source output reference residual frontier j : ℕ)
    (initial : MachineState) (hp : initial.pc = address 2)
    (h : Parameters n source output reference residual frontier initial)
    (hJ : initial.indices 92010 = j) (hj : j < n) :
    ∃ final,execute gramProgram (16*n+7) initial = some final ∧
      final.pc = address 5 ∧ Result n source output reference residual frontier j initial final := by
  have hs := columnSetup_execution {initial with pc:=0} rfl
  have hc := execute_call 2 3 columnSetup (by decide) rfl initial
    (columnSetupState initial) hp 5 hs.1 hs.2
  have hi := setup_invariant _ _ _ _ _ _ _ initial h hJ
  rcases loop_remaining n 0 n source output reference residual frontier j initial
    (callResult 2 3 (columnSetupState initial)) hi (by omega) hj with ⟨final,he,hpc,hw⟩
  refine ⟨final,?_,hpc,hw⟩
  have hall := NLAScalarTrialSelector.execute_trans gramProgram 6 (16*n+1) initial
    (callResult 2 3 (columnSetupState initial)) final hc he
  have ht : 6+(16*n+1) = 16*n+7 := by omega
  rw [ht] at hall
  exact hall

theorem gathered_complex_words (n source output reference residual frontier j : ℕ)
    (initial final : MachineState)
    (h : Result n source output reference residual frontier j initial final) :
    ∀ i,i < n →
      NLAPolynomialDegree.readComplex final.memory reference i =
        NLAPolynomialDegree.readComplex initial.memory source (i*n+j) ∧
      NLAPolynomialDegree.readComplex final.memory residual i =
        NLAPolynomialDegree.readComplex initial.memory source (i*n+j) := by
  intro i hi
  rcases h.words i hi with ⟨hr,hi',vr,vi⟩
  simp [NLAPolynomialDegree.readComplex,hr,hi',vr,vi]

end NLARootSeedPhysicalGramGatherLoop
end
