module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPointLoopWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPointPrefixWork

@[expose] public section

/-! Whole actual point scan from ordinary metadata. No gap, score, trace,
nonzero guard or loop certificate is an input. Its linear clock is literal. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorPointRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorGapMath NLAIndividualReferenceSelectorPointProgram
  NLAIndividualReferenceSelectorPointCache NLAIndividualReferenceSelectorPointPrefix

structure Result (initial final : MachineState) : Prop where
  gap : readComplex final.memory (initial.indices 114104) (initial.indices 114106)=(pointGap initial:ℂ)
  score : readComplex final.memory (initial.indices 114105) (initial.indices 114106)=(pointScore initial:ℂ)
  metadata : ∀ i,StableIndex i → final.indices i=initial.indices i
  counter : final.indices 114110=initial.indices 114100
  memory : ∀ a,(a<NLAIndividualReferenceSelectorPointTail.gapAddress initial ∨
      NLAIndividualReferenceSelectorPointTail.gapAddress initial+2 ≤ a) →
    (a<NLAIndividualReferenceSelectorPointTail.scoreAddress initial ∨
      NLAIndividualReferenceSelectorPointTail.scoreAddress initial+2 ≤ a) →
    final.memory a=initial.memory a
  reals : ∀ i,14 ≤ i → final.registers i=initial.registers i

theorem result_pc_transfer {initial final : MachineState} (h : Result initial final) (pc : ℕ) :
    Result initial {final with pc:=pc} := by exact {h with}

theorem tail_result (initial middle : MachineState) (h : Cache initial (initial.indices 114100) middle)
    (hSeparate : NLAIndividualReferenceSelectorPointTail.gapAddress initial+2 ≤
        NLAIndividualReferenceSelectorPointTail.scoreAddress initial ∨
      NLAIndividualReferenceSelectorPointTail.scoreAddress initial+2 ≤
        NLAIndividualReferenceSelectorPointTail.gapAddress initial) :
    Result initial (NLAIndividualReferenceSelectorPointTail.finished {middle with pc:=0}) := by
  have hGap : middle.registers 8=pointGap initial := by
    rw [pointGap,gapSq_eq_scan]
    exact h.minimum
  have hNode:=h.metadata 114106 (by unfold StableIndex;decide)
  have hGPtr:=h.metadata 114104 (by unfold StableIndex;decide)
  have hSPtr:=h.metadata 114105 (by unfold StableIndex;decide)
  have hAPtr:=h.metadata 114102 (by unfold StableIndex;decide)
  have hBPtr:=h.metadata 114103 (by unfold StableIndex;decide)
  have hGA : NLAIndividualReferenceSelectorPointTail.gapAddress {middle with pc:=0}=
      NLAIndividualReferenceSelectorPointTail.gapAddress initial := by
    simp only [NLAIndividualReferenceSelectorPointTail.gapAddress,hGPtr,hNode]
  have hSA : NLAIndividualReferenceSelectorPointTail.scoreAddress {middle with pc:=0}=
      NLAIndividualReferenceSelectorPointTail.scoreAddress initial := by
    simp only [NLAIndividualReferenceSelectorPointTail.scoreAddress,hSPtr,hNode]
  have hScore : NLAIndividualReferenceSelectorPointTail.scoreValue {middle with pc:=0}=pointScore initial := by
    simp only [NLAIndividualReferenceSelectorPointTail.scoreValue,
      NLAIndividualReferenceSelectorPointTail.productValue,pointScore,hGap,h.memory,hAPtr,hBPtr,hNode]
  have hWords:=NLAIndividualReferenceSelectorPointTail.finished_paired_words {middle with pc:=0}
    (by simpa only [hGA,hSA] using hSeparate)
  constructor
  · have hShift : readComplex (NLAIndividualReferenceSelectorPointTail.finished {middle with pc:=0}).memory
        (initial.indices 114104) (initial.indices 114106)=
      readComplex (NLAIndividualReferenceSelectorPointTail.finished {middle with pc:=0}).memory
        (NLAIndividualReferenceSelectorPointTail.gapAddress {middle with pc:=0}) 0 := by
      simp only [NLAIndividualReferenceSelectorPointTail.gapAddress,readComplex,hGPtr,hNode,Nat.mul_zero,Nat.add_zero]
    rw [hShift]
    simpa only [hGap] using hWords.1
  · have hShift : readComplex (NLAIndividualReferenceSelectorPointTail.finished {middle with pc:=0}).memory
        (initial.indices 114105) (initial.indices 114106)=
      readComplex (NLAIndividualReferenceSelectorPointTail.finished {middle with pc:=0}).memory
        (NLAIndividualReferenceSelectorPointTail.scoreAddress {middle with pc:=0}) 0 := by
      simp only [NLAIndividualReferenceSelectorPointTail.scoreAddress,readComplex,hSPtr,hNode,Nat.mul_zero,Nat.add_zero]
    rw [hShift]
    simpa only [hScore] using hWords.2
  · intro i hi
    exact (NLAIndividualReferenceSelectorPointTail.finished_indices {middle with pc:=0} i
      (by unfold StableIndex at hi;omega) (by unfold StableIndex at hi;omega)
      (by unfold StableIndex at hi;omega) (by unfold StableIndex at hi;omega)
      (by unfold StableIndex at hi;omega) (by unfold StableIndex at hi;omega)
      (by unfold StableIndex at hi;omega)).trans (h.metadata i hi)
  · exact (NLAIndividualReferenceSelectorPointTail.finished_indices {middle with pc:=0} 114110
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.counter
  · intro a hOutsideG hOutsideS
    have he:=NLAIndividualReferenceSelectorPointTail.finished_memory {middle with pc:=0} a
      (by rw [hGA];omega) (by rw [hGA];omega) (by rw [hSA];omega) (by rw [hSA];omega)
    exact he.trans (congrFun h.memory a)
  · intro i hi
    exact (NLAIndividualReferenceSelectorPointTail.finished_registers {middle with pc:=0} i hi).trans (h.reals i hi)

theorem pointProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hSeparate : NLAIndividualReferenceSelectorPointTail.gapAddress initial+2 ≤
        NLAIndividualReferenceSelectorPointTail.scoreAddress initial ∨
      NLAIndividualReferenceSelectorPointTail.scoreAddress initial+2 ≤
        NLAIndividualReferenceSelectorPointTail.gapAddress initial) :
    ∃ ticks final,execute pointProgram ticks initial=some final ∧ Halted pointProgram final ∧
      final.pc=address 10 ∧ ticks ≤ 50*(initial.indices 114100+1) ∧ Result initial final := by
  have heP:=prefix_execute initial hp
  obtain ⟨t,middle,heL,ht,hpc,h⟩:=NLAIndividualReferenceSelectorPointLoop.iterate initial
    (initial.indices 114100) 0 (prefixState initial) (by omega) (prefix_pc initial) (prefix_cache initial)
  let final:=callResult 10 (NLAIndividualReferenceSelectorPointTail.finished {middle with pc:=0})
  have heT : execute pointProgram 18 middle=some final :=
    execute_call 9 10 NLAIndividualReferenceSelectorPointTail.tailProgram (by decide) rfl middle _ hpc 17
      (NLAIndividualReferenceSelectorPointTail.program_correct {middle with pc:=0} rfl h.one h.two)
      (NLAIndividualReferenceSelectorPointTail.program_halted _)
  refine ⟨24+(t+18),final,?_,program_halted final rfl,rfl,by omega,?_⟩
  · rw [execute_add,heP,Option.bind_some,execute_add,heL,Option.bind_some]
    exact heT
  · exact result_pc_transfer (tail_result initial middle h hSeparate) (address 10)

end NLAIndividualReferenceSelectorPointRoot
end
