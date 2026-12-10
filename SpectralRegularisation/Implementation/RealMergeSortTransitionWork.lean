module

public import SpectralRegularisation.Implementation.RealMergePassRootWork
public import SpectralRegularisation.Implementation.RealMergeSortProgramWork

@[expose] public section

/-! One fully executed bottom-up sort level: run the ordinary-array pass,
exchange source and destination bases, double the width and return. -/
noncomputable section
set_option autoImplicit false
namespace NLARealMergeSortTransition
open DeterministicSpectralRegularisation NLARealMergeMemory NLARealMergePassProgram
  NLARealMergePassRoot NLARealMergeSortProgram NLAMergePass

def afterPass (s : MachineState) : MachineState :=
  let f:=Function.update s.indices 5016 (s.indices 5002)
  let f:=Function.update f 5002 (s.indices 5003)
  let f:=Function.update f 5003 (s.indices 5002)
  {s with pc:=6,indices:=Function.update f 5001 (s.indices 5001+s.indices 5001)}

theorem return_execute (s : MachineState)
    (hFetch : sortProgram[s.pc]?=some (.indexAdd 5016 5002 5014 49))
    (hZero : s.indices 5014=0) :
    execute sortProgram 4 s=some (afterPass s) := by
  have h49 : sortProgram[49]?=some (.indexAdd 5002 5003 5014 50):=rfl
  have h50 : sortProgram[50]?=some (.indexAdd 5003 5016 5014 51):=rfl
  have h51 : sortProgram[51]?=some (.indexAdd 5001 5001 5001 6):=rfl
  simp [execute,step,hFetch,h49,h50,h51,hZero,afterPass]

theorem sort_pass_correct (width source destination : ℕ) (xs : List ℝ)
    (hWidth : 0<width) (s : MachineState) (hpc : s.pc=7) (hZero : s.indices 5014=0)
    (hN : s.indices 5000=xs.length) (hW : s.indices 5001=width)
    (hSource : s.indices 5002=source) (hDestination : s.indices 5003=destination)
    (hRead : Reads s.memory source xs)
    (hSeparate : destination+xs.length ≤ source ∨ source+xs.length ≤ destination) :
    ∃ ticks final, execute sortProgram ticks s=some final ∧ final.pc=6 ∧
      final.memory=writeList s.memory destination (mergePass width xs) ∧
      final.indices 5000=xs.length ∧ final.indices 5001=width+width ∧
      final.indices 5002=destination ∧ final.indices 5003=source ∧ final.indices 5014=0 ∧
      Reads final.memory destination (mergePass width xs) ∧
      (∀ x, x<destination ∨ destination+xs.length≤x → final.memory x=s.memory x) ∧
      (∀ i, (20 ≤ i ∧ i < 5000) ∨ 5017 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i=s.registers i) ∧ ticks≤36*xs.length+6 := by
  obtain ⟨ticks,result,he,hFetch,hm,hoff,hReadD,hReadS,hOut,hI,hR,ht⟩:=
    pass_in_caller sortPrefix tail (.indexAdd 5016 5002 5014 49) width source destination xs hWidth s
      (by simpa only [sortPrefix_length] using hpc) hN hW hSource hDestination hRead hSeparate
  rw [←pass_embed] at he hFetch
  have hRN : result.indices 5000=xs.length:=(hI 5000 (by omega)).trans hN
  have hRW : result.indices 5001=width:=(hI 5001 (by omega)).trans hW
  have hRS : result.indices 5002=source:=(hI 5002 (by omega)).trans hSource
  have hRD : result.indices 5003=destination:=(hI 5003 (by omega)).trans hDestination
  have hRZ : result.indices 5014=0:=(hI 5014 (by omega)).trans hZero
  refine ⟨ticks+4,afterPass result,?_,rfl,hm,?_,?_,?_,?_,?_,hReadD,hOut,?_,hR,by omega⟩
  · rw [execute_add,he,Option.bind_some]
    exact return_execute result hFetch hRZ
  · simpa [afterPass] using hRN
  · simp [afterPass,hRW]
  · simp [afterPass,hRD]
  · simp [afterPass,hRS]
  · simpa [afterPass] using hRZ
  · intro i hi
    have h1 : i≠5001:=by omega
    have h2 : i≠5002:=by omega
    have h3 : i≠5003:=by omega
    have h16 : i≠5016:=by omega
    change Function.update (Function.update (Function.update
      (Function.update result.indices 5016 (result.indices 5002)) 5002 (result.indices 5003))
      5003 (result.indices 5002)) 5001 (result.indices 5001+result.indices 5001) i=_
    rw [Function.update_of_ne h1,Function.update_of_ne h3,
      Function.update_of_ne h2,Function.update_of_ne h16]
    exact hI i (by omega)

end NLARealMergeSortTransition
end
