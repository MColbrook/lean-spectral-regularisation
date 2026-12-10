module

public import SpectralRegularisation.Implementation.FastL1RecordMergeDataWork
public import SpectralRegularisation.Implementation.FastL1RecordCompareStepsWork

@[expose] public section

/-! Actual picked/emitted record transitions extend the remaining-span
invariant. All memory/read facts follow from the executed three-word copy. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergeTransitions
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1RecordMergeMachine NLAFastL1RecordMergeFrames NLAFastL1RecordMergeData

def afterLeft (s : MachineState) : MachineState:=emitted (pickedLeft s)

def afterRight (s : MachineState) : MachineState:=emitted (pickedRight s)

theorem data_pc {xs ys : List Record} {left right destination k : ℕ} {s : MachineState}
    (h : Data xs ys left right destination k s) (pc : ℕ) :
    Data xs ys left right destination k {s with pc:=pc} := by exact {h with}

theorem data_comparison {xs ys : List Record} {left right destination k : ℕ} {before after : MachineState}
    (h : Data xs ys left right destination k before)
    (g : NLAFastL1RecordCompareSteps.Frame before after) : Data xs ys left right destination k after := by
  have I (i : ℕ) (hi : i≠114340) (hj : i≠114341) : after.indices i=before.indices i:=g.indices i hi hj
  exact {
    left:=(I _ (by decide) (by decide)).trans h.left
    right:=(I _ (by decide) (by decide)).trans h.right
    output:=(I _ (by decide) (by decide)).trans h.output
    left_end:=(I _ (by decide) (by decide)).trans h.left_end
    right_end:=(I _ (by decide) (by decide)).trans h.right_end
    counter:=(I _ (by decide) (by decide)).trans h.counter
    total:=(I _ (by decide) (by decide)).trans h.total
    one:=(I _ (by decide) (by decide)).trans h.one
    zero:=(I _ (by decide) (by decide)).trans h.zero
    three:=(I _ (by decide) (by decide)).trans h.three
    read_left:=by simpa only [g.memory] using h.read_left
    read_right:=by simpa only [g.memory] using h.read_right}

theorem left_execute (s : MachineState) (hp : s.pc=30)
    (ho : s.indices 114337=1) (hz : s.indices 114338=0) (ht : s.indices 114339=3) :
    execute mergeProgram 14 s=some (afterLeft s) := by
  have he:=pick_left_execute s hp hz ht
  have ho' : (pickedLeft s).indices 114337=1:=by simpa [pickedLeft] using ho
  rw [show (14:ℕ)=2+12 by decide,execute_add,he,Option.bind_some]
  exact emitted_execute (pickedLeft s) rfl ho'

theorem right_execute (s : MachineState) (hp : s.pc=32)
    (ho : s.indices 114337=1) (hz : s.indices 114338=0) (ht : s.indices 114339=3) :
    execute mergeProgram 14 s=some (afterRight s) := by
  have he:=pick_right_execute s hp hz ht
  have ho' : (pickedRight s).indices 114337=1:=by simpa [pickedRight] using ho
  rw [show (14:ℕ)=2+12 by decide,execute_add,he,Option.bind_some]
  exact emitted_execute (pickedRight s) rfl ho'

theorem left_data (x : Record) (xs ys : List Record) (left right destination k : ℕ)
    (s : MachineState) (h : Data (x::xs) ys left right destination k s)
    (hSepL : destination+3*((x::xs).length+ys.length) ≤ left ∨ left+3*(x::xs).length ≤ destination)
    (hSepR : destination+3*((x::xs).length+ys.length) ≤ right ∨ right+3*ys.length ≤ destination) :
    Data xs ys (left+3) right (destination+3) (k+1) (afterLeft s) := by
  have hHead:=reads_head s.memory left x xs h.read_left
  have hRead : readRecord (pickedLeft s).memory ((pickedLeft s).indices 114342) 0=x:=by
    simpa [pickedLeft,h.left] using hHead
  have hSep : destination+3 ≤ left ∨ left+3 ≤ destination:=by
    simp only [List.length_cons] at hSepL
    omega
  have hMem : (afterLeft s).memory=writeRows s.memory destination [x]:=by
    have he:=emitted_record (pickedLeft s) x hRead (by
      simpa [pickedLeft,h.left,h.output] using hSep)
    simpa [afterLeft,pickedLeft,h.output] using he
  apply after_left x xs ys left right destination k s (afterLeft s) h hMem
  · change (emitted (pickedLeft s)).indices 114330=_
    rw [emitted_index_frame _ _ (by decide) (by decide) (by decide)]
    simp [pickedLeft,h.left]
  · change (emitted (pickedLeft s)).indices 114331=_
    rw [emitted_index_frame _ _ (by decide) (by decide) (by decide)]
    simpa [pickedLeft] using h.right
  · simpa [afterLeft,pickedLeft,h.output] using (emitted_indices (pickedLeft s)).2.1
  · simpa [afterLeft,pickedLeft,h.counter] using (emitted_indices (pickedLeft s)).2.2
  · intro i hi
    have h330 : i≠114330:=by simp [StableIndex] at hi;omega
    have h332 : i≠114332:=by simp [StableIndex] at hi;omega
    have h336 : i≠114336:=by simp [StableIndex] at hi;omega
    have h342 : i≠114342:=by simp [StableIndex] at hi;omega
    exact (emitted_index_frame (pickedLeft s) i h342 h332 h336).trans (by simp [pickedLeft,h342,h330])
  · exact hSepL
  · exact hSepR

theorem right_data (y : Record) (xs ys : List Record) (left right destination k : ℕ)
    (s : MachineState) (h : Data xs (y::ys) left right destination k s)
    (hSepL : destination+3*(xs.length+(y::ys).length) ≤ left ∨ left+3*xs.length ≤ destination)
    (hSepR : destination+3*(xs.length+(y::ys).length) ≤ right ∨ right+3*(y::ys).length ≤ destination) :
    Data xs ys left (right+3) (destination+3) (k+1) (afterRight s) := by
  have hHead:=reads_head s.memory right y ys h.read_right
  have hRead : readRecord (pickedRight s).memory ((pickedRight s).indices 114342) 0=y:=by
    simpa [pickedRight,h.right] using hHead
  have hSep : destination+3 ≤ right ∨ right+3 ≤ destination:=by
    simp only [List.length_cons] at hSepR
    omega
  have hMem : (afterRight s).memory=writeRows s.memory destination [y]:=by
    have he:=emitted_record (pickedRight s) y hRead (by
      simpa [pickedRight,h.right,h.output] using hSep)
    simpa [afterRight,pickedRight,h.output] using he
  apply after_right y xs ys left right destination k s (afterRight s) h hMem
  · change (emitted (pickedRight s)).indices 114330=_
    rw [emitted_index_frame _ _ (by decide) (by decide) (by decide)]
    simpa [pickedRight] using h.left
  · change (emitted (pickedRight s)).indices 114331=_
    rw [emitted_index_frame _ _ (by decide) (by decide) (by decide)]
    simp [pickedRight,h.right]
  · simpa [afterRight,pickedRight,h.output] using (emitted_indices (pickedRight s)).2.1
  · simpa [afterRight,pickedRight,h.counter] using (emitted_indices (pickedRight s)).2.2
  · intro i hi
    have h331 : i≠114331:=by simp [StableIndex] at hi;omega
    have h332 : i≠114332:=by simp [StableIndex] at hi;omega
    have h336 : i≠114336:=by simp [StableIndex] at hi;omega
    have h342 : i≠114342:=by simp [StableIndex] at hi;omega
    exact (emitted_index_frame (pickedRight s) i h342 h332 h336).trans (by simp [pickedRight,h342,h331])
  · exact hSepL
  · exact hSepR

end NLAFastL1RecordMergeTransitions
end
