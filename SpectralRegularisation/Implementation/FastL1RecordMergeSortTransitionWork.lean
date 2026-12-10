module

public import SpectralRegularisation.Implementation.FastL1RecordMergePassRootWork
public import SpectralRegularisation.Implementation.FastL1RecordMergeSortProgramWork

@[expose] public section

/-! Typed record port of RealMergeSortTransition (attributed existing control).
 One fully executed bottom-up sort level: run the ordinary-array pass,
exchange source and destination bases, double the width and return. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergeSortTransition
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory NLAFastL1RecordMergePassProgram
  NLAFastL1RecordMergePassRoot NLAFastL1RecordMergeSortProgram NLAMergePass

def afterPass (s : MachineState) : MachineState :=
  let f:=Function.update s.indices 114372 (s.indices 114352)
  let f:=Function.update f 114352 (s.indices 114353)
  let f:=Function.update f 114353 (s.indices 114352)
  {s with pc:=6,indices:=Function.update f 114351 (s.indices 114351+s.indices 114351)}

theorem return_execute (s : MachineState)
    (hFetch : sortProgram[s.pc]?=some (.indexAdd 114372 114352 114370 75))
    (hZero : s.indices 114370=0) :
    execute sortProgram 4 s=some (afterPass s) := by
  have h49 : sortProgram[75]?=some (.indexAdd 114352 114353 114370 76):=rfl
  have h50 : sortProgram[76]?=some (.indexAdd 114353 114372 114370 77):=rfl
  have h51 : sortProgram[77]?=some (.indexAdd 114351 114351 114351 6):=rfl
  simp [execute,step,hFetch,h49,h50,h51,hZero,afterPass]

theorem sort_pass_correct (width source destination : ℕ) (xs : List Record)
    (hWidth : 0<width) (s : MachineState) (hpc : s.pc=7) (hZero : s.indices 114370=0)
    (hN : s.indices 114350=xs.length) (hW : s.indices 114351=width)
    (hSource : s.indices 114352=source) (hDestination : s.indices 114353=destination)
    (hRead : ReadsRows s.memory source xs)
    (hSeparate : destination+3*xs.length ≤ source ∨ source+3*xs.length ≤ destination) :
    ∃ ticks final, execute sortProgram ticks s=some final ∧ final.pc=6 ∧
      final.memory=writeRows s.memory destination (mergePass width xs) ∧
      final.indices 114350=xs.length ∧ final.indices 114351=width+width ∧
      final.indices 114352=destination ∧ final.indices 114353=source ∧ final.indices 114370=0 ∧
      ReadsRows final.memory destination (mergePass width xs) ∧
      (∀ x, x<destination ∨ destination+3*xs.length≤x → final.memory x=s.memory x) ∧
      (∀ i, i<114320 ∨ 114373 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 6 ≤ i → final.registers i=s.registers i) ∧ ticks≤64*xs.length+6 := by
  obtain ⟨ticks,result,he,hFetch,hm,hoff,hReadD,hReadS,hOut,hI,hR,ht⟩:=
    pass_in_caller sortPrefix tail (.indexAdd 114372 114352 114370 75) width source destination xs hWidth s
      (by simpa only [sortPrefix_length] using hpc) hN hW hSource hDestination hRead hSeparate
  rw [←pass_embed] at he hFetch
  have hRN : result.indices 114350=xs.length:=(hI 114350 (by omega)).trans hN
  have hRW : result.indices 114351=width:=(hI 114351 (by omega)).trans hW
  have hRS : result.indices 114352=source:=(hI 114352 (by omega)).trans hSource
  have hRD : result.indices 114353=destination:=(hI 114353 (by omega)).trans hDestination
  have hRZ : result.indices 114370=0:=(hI 114370 (by omega)).trans hZero
  refine ⟨ticks+4,afterPass result,?_,rfl,hm,?_,?_,?_,?_,?_,hReadD,hOut,?_,hR,by omega⟩
  · rw [execute_add,he,Option.bind_some]
    exact return_execute result hFetch hRZ
  · simpa [afterPass] using hRN
  · simp [afterPass,hRW]
  · simp [afterPass,hRD]
  · simp [afterPass,hRS]
  · simpa [afterPass] using hRZ
  · intro i hi
    have h1 : i≠114351:=by omega
    have h2 : i≠114352:=by omega
    have h3 : i≠114353:=by omega
    have h16 : i≠114372:=by omega
    change Function.update (Function.update (Function.update
      (Function.update result.indices 114372 (result.indices 114352)) 114352 (result.indices 114353))
      114353 (result.indices 114352)) 114351 (result.indices 114351+result.indices 114351) i=_
    rw [Function.update_of_ne h1,Function.update_of_ne h3,
      Function.update_of_ne h2,Function.update_of_ne h16]
    exact hI i (by omega)

end NLAFastL1RecordMergeSortTransition
end
