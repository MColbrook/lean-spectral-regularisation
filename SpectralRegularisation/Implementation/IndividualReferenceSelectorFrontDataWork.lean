module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorFrontProgramWork

@[expose] public section

/-! Raw three-array boundary and the exact written prefix of the actual
gap/score/count/max loop. No prefix, gap or source-value promise is an
input to the eventual whole selector. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorFrontData
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAIndividualReferenceSelector
open scoped Classical

def badBefore (initial : MachineState) (j : ℕ) : ℕ :=
  ((List.range j).filter (fun i=>decide ((initial.registers 114001)^2<score initial i))).length

def maxBefore (initial : MachineState) (j : ℕ) : ℝ :=
  (List.range j).foldl (fun best i=>max best (ratioSq initial i)) 1

def PublicIndex (i : ℕ) : Prop := i≠31 ∧
  (i<114010 ∨ 114014 ≤ i) ∧ (i<114100 ∨ 114200 ≤ i)

structure SourcesBefore (initial : MachineState) : Prop where
  nodes : initial.indices 114001+2*initial.indices 0 ≤ initial.indices 31
  alpha : initial.indices 114002+2*initial.indices 0 ≤ initial.indices 31
  beta : initial.indices 114003+2*initial.indices 0 ≤ initial.indices 31

structure Cache (initial : MachineState) (j : ℕ) (s : MachineState) : Prop where
  zero : s.indices 114109=0
  one : s.indices 114161=1
  two : s.indices 114162=2
  count : s.indices 114100=initial.indices 0
  nodes : s.indices 114101=initial.indices 114001
  alpha : s.indices 114102=initial.indices 114002
  beta : s.indices 114103=initial.indices 114003
  gap : s.indices 114104=initial.indices 31
  score : s.indices 114105=initial.indices 31+2*initial.indices 0
  source_frontier : s.indices 114107=initial.indices 31
  output_end : s.indices 114108=initial.indices 31+4*initial.indices 0
  gap_public : s.indices 114010=initial.indices 31
  score_public : s.indices 114011=initial.indices 31+2*initial.indices 0
  weights_public : s.indices 114012=initial.indices 31+4*initial.indices 0
  counter : s.indices 114106=j
  bad_count : s.indices 114013=badBefore initial j
  maximum : s.registers 14=maxBefore initial j
  q_squared : s.registers 15=(initial.registers 114001)^2
  ratio_factor : s.registers 16=(initial.registers 114000)^2/((2:ℝ)^32*(initial.indices 0:ℝ)^2)
  active_cutoff : s.registers 17=256
  metadata : ∀ i,PublicIndex i → s.indices i=initial.indices i
  reals : ∀ i,24 ≤ i → s.registers i=initial.registers i
  memory : ∀ a,a < initial.indices 31 ∨ initial.indices 31+4*initial.indices 0 ≤ a → s.memory a=initial.memory a
  gap_words : ∀ i,i < j → readComplex s.memory (initial.indices 31) i=
    (gapSq (initial.indices 0) initial.memory (initial.indices 114001) i:ℂ)
  score_words : ∀ i,i < j → readComplex s.memory (initial.indices 31+2*initial.indices 0) i=(NLAIndividualReferenceSelector.score initial i:ℂ)

theorem cache_pc_transfer {initial s : MachineState} {j : ℕ} (h : Cache initial j s) (pc : ℕ) :
    Cache initial j {s with pc:=pc} := by exact {h with}

theorem badBefore_zero (initial : MachineState) : badBefore initial 0=0 := rfl
theorem maxBefore_zero (initial : MachineState) : maxBefore initial 0=1 := rfl

theorem badBefore_succ (initial : MachineState) (j : ℕ) :
    badBefore initial (j+1)=badBefore initial j+
      (if (initial.registers 114001)^2<score initial j then 1 else 0) := by
  by_cases h : (initial.registers 114001)^2<score initial j <;>
    simp [badBefore,List.range_succ,List.filter_append,h]

theorem maxBefore_succ (initial : MachineState) (j : ℕ) :
    maxBefore initial (j+1)=max (maxBefore initial j) (ratioSq initial j) := by
  simp [maxBefore,List.range_succ,List.foldl_append]

theorem badBefore_final (initial : MachineState) : badBefore initial (initial.indices 0)=badCount initial := rfl
theorem maxBefore_final (initial : MachineState) : maxBefore initial (initial.indices 0)=maxRatio initial := rfl

end NLAIndividualReferenceSelectorFrontData
end
