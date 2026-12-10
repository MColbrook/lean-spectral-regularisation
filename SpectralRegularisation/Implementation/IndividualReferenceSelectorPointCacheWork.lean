module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorDistanceWork

@[expose] public section

/-! Actual point-loop invariant. Its center words, loop counter, scanned
minimum, source metadata and full memory equality are all constructed by
executed kernels. The public raw endpoint never takes this as an input. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorPointCache
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAIndividualReferenceSelector NLAIndividualReferenceSelectorGapMath

def StableIndex (i : ℕ) : Prop := i<114110 ∨ 114150 ≤ i

def pointGap (initial : MachineState) : ℝ := gapSq (initial.indices 114100)
  initial.memory (initial.indices 114101) (initial.indices 114106)

def pointScore (initial : MachineState) : ℝ :=
  if pointGap initial=0 then 0 else
    initial.memory (initial.indices 114102+2*initial.indices 114106)*
      initial.memory (initial.indices 114103+2*initial.indices 114106)/pointGap initial

structure Cache (initial : MachineState) (j : ℕ) (s : MachineState) : Prop where
  metadata : ∀ i,StableIndex i → s.indices i=initial.indices i
  one : s.indices 114131=1
  two : s.indices 114132=2
  counter : s.indices 114110=j
  real_center : s.registers 0=initial.memory (initial.indices 114101+2*initial.indices 114106)
  imaginary_center : s.registers 1=initial.memory (initial.indices 114101+2*initial.indices 114106+1)
  minimum : s.registers 8=scan (distanceSq initial.memory (initial.indices 114101) (initial.indices 114106))
    (initial.indices 114106) j
  memory : s.memory=initial.memory
  reals : ∀ i,14 ≤ i → s.registers i=initial.registers i

theorem Cache.pc_transfer {initial s : MachineState} {j : ℕ} (h : Cache initial j s) (pc : ℕ) :
    Cache initial j {s with pc:=pc} := by exact {h with}

theorem Cache.distance_value {initial s : MachineState} {j : ℕ} (h : Cache initial j s) :
    NLAIndividualReferenceSelectorDistance.distanceValue s=
      distanceSq initial.memory (initial.indices 114101) (initial.indices 114106) j := by
  have hNodes:=h.metadata 114101 (by unfold StableIndex;decide)
  simp only [NLAIndividualReferenceSelectorDistance.distanceValue,
    NLAIndividualReferenceSelectorDistance.realDifference,NLAIndividualReferenceSelectorDistance.imagDifference,
    h.real_center,h.imaginary_center,h.memory,hNodes,h.counter,
    distanceSq,readComplex,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

theorem Cache.after_distance {initial s : MachineState} {j : ℕ} (h : Cache initial j s) :
    Cache initial j (NLAIndividualReferenceSelectorDistance.finished s) := by
  constructor
  · intro i hi
    exact (NLAIndividualReferenceSelectorDistance.finished_indices s i
      (by unfold StableIndex at hi;omega) (by unfold StableIndex at hi;omega)
      (by unfold StableIndex at hi;omega)).trans (h.metadata i hi)
  · exact (NLAIndividualReferenceSelectorDistance.finished_indices s 114131 (by decide) (by decide) (by decide)).trans h.one
  · exact (NLAIndividualReferenceSelectorDistance.finished_indices s 114132 (by decide) (by decide) (by decide)).trans h.two
  · exact (NLAIndividualReferenceSelectorDistance.finished_indices s 114110 (by decide) (by decide) (by decide)).trans h.counter
  · exact (NLAIndividualReferenceSelectorDistance.finished_registers s 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.real_center
  · exact (NLAIndividualReferenceSelectorDistance.finished_registers s 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.imaginary_center
  · exact (NLAIndividualReferenceSelectorDistance.finished_registers s 8
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.minimum
  · exact h.memory
  · intro i hi
    exact (NLAIndividualReferenceSelectorDistance.finished_registers s i
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (h.reals i hi)

end NLAIndividualReferenceSelectorPointCache
end
