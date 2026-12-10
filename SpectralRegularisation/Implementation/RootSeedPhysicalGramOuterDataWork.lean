module

public import SpectralRegularisation.Implementation.RootSeedPhysicalGramColumnWork

@[expose] public section

/-! The outer GS invariant records only computed columns and scales,
actual source words, saved-register frames and the allocated workspace. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramOuterData
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram
  NLARootSeedPhysicalGramState NLARootSeedPhysicalGramParameters
  NLARootSeedPhysicalGramVector NLARootSeedPhysicalGramMath
  NLARootSeedGramSchmidt

def StableIndex (i : ℕ) : Prop :=
  90000 ≤ i ∧ i ≠ 92010 ∧ i ≠ 92011 ∧ i ≠ 92012 ∧ (i < 92020 ∨ 92024 ≤ i)

structure Invariant (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : ℕ)
    (prepared s : MachineState) : Prop
    extends Parameters n source output reference residual frontier s where
  pc : s.pc = address 1
  counter : s.indices 92010 = j
  nonzero : ∀ i,c i ≠ 0
  source_vectors : ∀ i : Fin n,matrixColumn n source s.memory i = f i
  columns : ∀ i : Fin n,i.val < j → outputColumn n output s.memory i = scaledGram f c i
  squared_window : ∀ i : Fin n,i.val < j →
    (127/128:ℝ) ≤ ‖scaledGram f c i‖^2 ∧ ‖scaledGram f c i‖^2 ≤ 1
  memory : ∀ a,a < output ∨ frontier ≤ a → s.memory a = prepared.memory a
  indices : ∀ i,StableIndex i → s.indices i = prepared.indices i
  reals : ∀ i,200 ≤ i → s.registers i = prepared.registers i

theorem advance_parameters (n source output reference residual frontier : ℕ) (s : MachineState)
    (h : Parameters n source output reference residual frontier s) :
    Parameters n source output reference residual frontier (outerAdvanceState s) := by
  apply h.transfer
  intro i hi
  simp [fixedIndices] at hi
  rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;>
    subst i <;> simp [outerAdvanceState]

theorem initialized_invariant (n source output reference residual frontier : ℕ) (prepared : MachineState)
    (h : Parameters n source output reference residual frontier prepared)
    (hJ : prepared.indices 92010 = 0) :
    Invariant n source output reference residual frontier (matrixColumn n source prepared.memory)
      (fun _ => 1) 0 prepared {prepared with pc:=address 1} := by
  refine ⟨h.pc_transfer _,rfl,hJ,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i; exact one_ne_zero
  · intro i; rfl
  · intro i hi; omega
  · intro i hi; omega
  · intro i hi; rfl
  · intro i hi; rfl
  · intro i hi; rfl

theorem outer_round (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : ℕ)
    (prepared s : MachineState) (hf : LinearIndependent ℂ f)
    (h : Invariant n source output reference residual frontier f c j prepared s) (hj : j < n) :
    ∃ ticks final nextScales,execute gramProgram ticks s = some final ∧
      ticks ≤ (44*n+28)*j+131*n+247 ∧
      Invariant n source output reference residual frontier f nextScales (j+1) prepared final := by
  let index : Fin n := ⟨j,hj⟩
  let entered : MachineState := {s with pc:=address 2}
  have hg : execute gramProgram 1 s = some entered := by
    simpa [entered,h.counter,h.count,hj] using NLARootSeedPhysicalGramControl.outer_guard s h.pc
  rcases NLARootSeedPhysicalGramColumn.column_correct _ _ _ _ _ _ f c index hf h.nonzero
      entered rfl (h.toParameters.pc_transfer _) h.counter h.source_vectors h.columns with
    ⟨ticks,column,he,hpc,hClock,hC⟩
  let nextScales := updatedScale c index (NLARootSeedPhysicalGramNormalize.computedScale column)
  let final := callResult 12 1 (outerAdvanceState column)
  have hAdvance := outerAdvance_execution {column with pc:=0} rfl
  have ha : execute gramProgram 2 column = some final :=
    execute_call 12 1 outerAdvance (by decide) rfl column (outerAdvanceState column) hpc 1
      hAdvance.1 hAdvance.2
  have hgc := NLAScalarTrialSelector.execute_trans gramProgram 1 ticks s entered column hg he
  have hall := NLAScalarTrialSelector.execute_trans gramProgram (1+ticks) 2 s column final hgc ha
  change ticks ≤ (44*n+28)*j+131*n+244 at hClock
  refine ⟨1+ticks+2,final,nextScales,hall,by omega,?_⟩
  refine ⟨(advance_parameters _ _ _ _ _ _ column hC.toParameters).call_transfer 12 1,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (outerAdvanceState column).indices 92010 = j+1
    simp [outerAdvanceState,hC.column,hC.one,index]
  · exact updatedScale_ne_zero c index _ h.nonzero hC.scale_positive
  · intro i
    have he := source_column_prefix_eq n source output column.memory s.memory h.source_span
      (fun a ha => hC.memory a (Or.inl ha)) i
    exact he.trans (h.source_vectors i)
  · intro i hi
    change outputColumn n output column.memory i = scaledGram f nextScales i
    by_cases hij : i.val = j
    · have heq : i=index := Fin.ext hij
      subst i
      exact hC.normalized_column
    · have hil : i.val < j := by omega
      have hs := updatedScale_previous f c index i
        (NLARootSeedPhysicalGramNormalize.computedScale column) hil
      exact (hC.previous_columns i hil).trans hs.symm
  · intro i hi
    by_cases hij : i.val = j
    · have heq : i=index := Fin.ext hij
      subst i
      have hw := hC.squared_window
      rw [hC.normalized_column] at hw
      exact hw
    · have hil : i.val < j := by omega
      have hs := updatedScale_previous f c index i
        (NLARootSeedPhysicalGramNormalize.computedScale column) hil
      simpa only [nextScales,hs] using h.squared_window i hil
  · intro a ha
    exact (hC.memory a ha).trans (h.memory a ha)
  · intro i hi
    change (outerAdvanceState column).indices i = prepared.indices i
    rw [show (outerAdvanceState column).indices i = column.indices i by
      simp [outerAdvanceState,hi.2.1]]
    exact (hC.indices i hi.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2).trans (h.indices i hi)
  · intro i hi
    exact (hC.reals i hi).trans (h.reals i hi)

end NLARootSeedPhysicalGramOuterData
end
