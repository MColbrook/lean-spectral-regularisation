module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPowerMathWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorBestPrefixWork

@[expose] public section

/-! Physical state boundary after the executed gap/score and power-table
producers. Every field is discharged from their actual outputs at the root. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorWeightData
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorPowerMath NLAIndividualReferenceSelectorBestPrefix

def PublicIndex (i : ℕ) : Prop := i≠31 ∧
  (i<114010 ∨ 114017 ≤ i) ∧ (i<114100 ∨ 115000 ≤ i)

structure Stable (initial s : MachineState) : Prop where
  dimension : s.indices 0=initial.indices 0
  gap_pointer : s.indices 114010=initial.indices 31
  score_pointer : s.indices 114011=initial.indices 31+2*initial.indices 0
  weight_pointer : s.indices 114012=initial.indices 31+4*initial.indices 0
  frontier : s.indices 31=initial.indices 31+5*initial.indices 0+NLAIndividualReferenceSelector.depth initial
  depth : s.indices 114181=NLAIndividualReferenceSelector.depth initial
  table : s.indices 114180=initial.indices 31+5*initial.indices 0
  bad : s.indices 114013=badCount initial
  factor : s.registers 16=(initial.registers 114000)^2/((2:ℝ)^32*(initial.indices 0:ℝ)^2)
  cutoff : s.registers 17=256
  metadata : ∀ i,PublicIndex i → s.indices i=initial.indices i
  reals : ∀ i,24 ≤ i → s.registers i=initial.registers i
  memory : ∀ a,a < initial.indices 31 ∨ initial.indices 31+5*initial.indices 0+NLAIndividualReferenceSelector.depth initial ≤ a →
    s.memory a=initial.memory a
  gap_words : ∀ i,i < initial.indices 0 → readComplex s.memory (initial.indices 31) i=
    (gapSq (initial.indices 0) initial.memory (initial.indices 114001) i:ℂ)
  score_words : ∀ i,i < initial.indices 0 → readComplex s.memory (initial.indices 31+2*initial.indices 0) i=
    (NLAIndividualReferenceSelector.score initial i:ℂ)
  table_words : ∀ i,i < NLAIndividualReferenceSelector.depth initial →
    s.memory (initial.indices 31+5*initial.indices 0+i)=powerValue i

structure Cache (initial : MachineState) (j : ℕ) (s : MachineState) : Prop where
  stable : Stable initial s
  counter : s.indices 114200=j
  total : s.indices 114014=sumBefore (weight initial) j
  best : BestPrefix (weight initial) j (s.indices 114015) (s.indices 114220)
  one : s.indices 114230=1
  zero : s.indices 114231=0
  words : ∀ i,i < j → s.memory (initial.indices 31+4*initial.indices 0+i)=(weight initial i:ℝ)

theorem stable_pc_transfer {initial s : MachineState} (h : Stable initial s) (pc : ℕ) :
    Stable initial {s with pc:=pc} := by exact {h with}

theorem cache_pc_transfer {initial s : MachineState} {j : ℕ} (h : Cache initial j s) (pc : ℕ) :
    Cache initial j {s with pc:=pc} := by exact {h with stable:=stable_pc_transfer h.stable pc}

end NLAIndividualReferenceSelectorWeightData
end
