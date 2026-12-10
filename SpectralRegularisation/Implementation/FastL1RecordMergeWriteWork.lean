module

public import SpectralRegularisation.Implementation.FastL1RecordMergeTransitionsWork

@[expose] public section

/-! Exact heap effects of one executed three-word emission. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergeWrite
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1RecordMergeMachine NLAFastL1RecordMergeFrames NLAFastL1RecordMergeData
  NLAFastL1RecordMergeTransitions

theorem left_memory (x : Record) (xs ys : List Record) (left right destination k : ℕ)
    (s : MachineState) (h : Data (x::xs) ys left right destination k s)
    (hSepL : destination+3*((x::xs).length+ys.length) ≤ left ∨ left+3*(x::xs).length ≤ destination) :
    (afterLeft s).memory=writeRows s.memory destination [x] := by
  have hHead:=reads_head s.memory left x xs h.read_left
  have hRead : readRecord (pickedLeft s).memory ((pickedLeft s).indices 114342) 0=x:=by
    simpa [pickedLeft,h.left] using hHead
  have hSep : destination+3 ≤ left ∨ left+3 ≤ destination:=by
    simp only [List.length_cons] at hSepL
    omega
  have he:=emitted_record (pickedLeft s) x hRead (by
    simpa [pickedLeft,h.left,h.output] using hSep)
  simpa [afterLeft,pickedLeft,h.output] using he

theorem right_memory (y : Record) (xs ys : List Record) (left right destination k : ℕ)
    (s : MachineState) (h : Data xs (y::ys) left right destination k s)
    (hSepR : destination+3*(xs.length+(y::ys).length) ≤ right ∨ right+3*(y::ys).length ≤ destination) :
    (afterRight s).memory=writeRows s.memory destination [y] := by
  have hHead:=reads_head s.memory right y ys h.read_right
  have hRead : readRecord (pickedRight s).memory ((pickedRight s).indices 114342) 0=y:=by
    simpa [pickedRight,h.right] using hHead
  have hSep : destination+3 ≤ right ∨ right+3 ≤ destination:=by
    simp only [List.length_cons] at hSepR
    omega
  have he:=emitted_record (pickedRight s) y hRead (by
    simpa [pickedRight,h.right,h.output] using hSep)
  simpa [afterRight,pickedRight,h.output] using he

end NLAFastL1RecordMergeWrite
end
