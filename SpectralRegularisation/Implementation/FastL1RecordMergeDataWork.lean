module

public import SpectralRegularisation.Implementation.FastL1RecordMergeFramesWork

@[expose] public section

/-! Remaining ordinary record spans for the actual merge loop. Generic
memory framing reuses scalar writeList on the flattened three-word rows. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergeData
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1RecordMergeMachine NLAFastL1RecordMergeFrames

structure Data (xs ys : List Record) (leftBase rightBase destinationBase k : ℕ) (s : MachineState) : Prop where
  left : s.indices 114330=leftBase
  right : s.indices 114331=rightBase
  output : s.indices 114332=destinationBase
  left_end : s.indices 114333=leftBase+3*xs.length
  right_end : s.indices 114334=rightBase+3*ys.length
  counter : s.indices 114336=k
  total : s.indices 114335=k+xs.length+ys.length
  one : s.indices 114337=1
  zero : s.indices 114338=0
  three : s.indices 114339=3
  read_left : ReadsRows s.memory leftBase xs
  read_right : ReadsRows s.memory rightBase ys

def StableIndex (i : ℕ) : Prop := i∈[114333,114334,114335,114337,114338,114339]

theorem setup_data (xs ys : List Record) (left right destination : ℕ) (s : MachineState)
    (hN : s.indices 114320=xs.length) (hM : s.indices 114321=ys.length)
    (hL : s.indices 114322=left) (hR : s.indices 114323=right)
    (hD : s.indices 114324=destination)
    (hReadL : ReadsRows s.memory left xs) (hReadR : ReadsRows s.memory right ys) :
    Data xs ys left right destination 0 (setupState s) := by
  have hp:=setup_pointers s
  have he:=setup_limits s
  have hc:=setup_constants s
  exact {
    left:=by simpa only [hL] using hp.1
    right:=by simpa only [hR] using hp.2.1
    output:=by simpa only [hD] using hp.2.2
    left_end:=by simpa only [hL,hN] using he.1
    right_end:=by simpa only [hR,hM] using he.2.1
    counter:=he.2.2.2
    total:=by simpa only [hN,hM,Nat.zero_add] using he.2.2.1
    one:=hc.1
    zero:=hc.2.1
    three:=hc.2.2
    read_left:=hReadL
    read_right:=hReadR}

theorem after_left (x : Record) (xs ys : List Record) (left right destination k : ℕ)
    (before after : MachineState) (h : Data (x::xs) ys left right destination k before)
    (hMem : after.memory=writeRows before.memory destination [x])
    (hLeft : after.indices 114330=left+3) (hRight : after.indices 114331=right)
    (hOut : after.indices 114332=destination+3) (hCount : after.indices 114336=k+1)
    (hKeep : ∀ i,StableIndex i → after.indices i=before.indices i)
    (hSepL : destination+3*((x::xs).length+ys.length) ≤ left ∨ left+3*(x::xs).length ≤ destination)
    (hSepR : destination+3*((x::xs).length+ys.length) ≤ right ∨ right+3*ys.length ≤ destination) :
    Data xs ys (left+3) right (destination+3) (k+1) after := by
  have hTail:=reads_tail before.memory left x xs h.read_left
  have hNewL:=reads_writeRows before.memory (left+3) destination xs [x] hTail (by
    simp only [List.length_cons,List.length_nil] at hSepL ⊢
    omega)
  have hNewR:=reads_writeRows before.memory right destination ys [x] h.read_right (by
    simp only [List.length_cons,List.length_nil] at hSepR ⊢
    omega)
  refine {
    left:=hLeft
    right:=hRight
    output:=hOut
    left_end:=?_
    right_end:=?_
    counter:=hCount
    total:=?_
    one:=(hKeep _ (by simp [StableIndex])).trans h.one
    zero:=(hKeep _ (by simp [StableIndex])).trans h.zero
    three:=(hKeep _ (by simp [StableIndex])).trans h.three
    read_left:=?_
    read_right:=?_}
  · rw [hKeep _ (by simp [StableIndex]),h.left_end]
    simp only [List.length_cons]
    omega
  · exact (hKeep _ (by simp [StableIndex])).trans h.right_end
  · rw [hKeep _ (by simp [StableIndex]),h.total]
    simp only [List.length_cons]
    omega
  · rw [hMem]
    exact hNewL
  · rw [hMem]
    exact hNewR

theorem after_right (y : Record) (xs ys : List Record) (left right destination k : ℕ)
    (before after : MachineState) (h : Data xs (y::ys) left right destination k before)
    (hMem : after.memory=writeRows before.memory destination [y])
    (hLeft : after.indices 114330=left) (hRight : after.indices 114331=right+3)
    (hOut : after.indices 114332=destination+3) (hCount : after.indices 114336=k+1)
    (hKeep : ∀ i,StableIndex i → after.indices i=before.indices i)
    (hSepL : destination+3*(xs.length+(y::ys).length) ≤ left ∨ left+3*xs.length ≤ destination)
    (hSepR : destination+3*(xs.length+(y::ys).length) ≤ right ∨ right+3*(y::ys).length ≤ destination) :
    Data xs ys left (right+3) (destination+3) (k+1) after := by
  have hTail:=reads_tail before.memory right y ys h.read_right
  have hNewL:=reads_writeRows before.memory left destination xs [y] h.read_left (by
    simp only [List.length_cons,List.length_nil] at hSepL ⊢
    omega)
  have hNewR:=reads_writeRows before.memory (right+3) destination ys [y] hTail (by
    simp only [List.length_cons,List.length_nil] at hSepR ⊢
    omega)
  refine {
    left:=hLeft
    right:=hRight
    output:=hOut
    left_end:=?_
    right_end:=?_
    counter:=hCount
    total:=?_
    one:=(hKeep _ (by simp [StableIndex])).trans h.one
    zero:=(hKeep _ (by simp [StableIndex])).trans h.zero
    three:=(hKeep _ (by simp [StableIndex])).trans h.three
    read_left:=?_
    read_right:=?_}
  · exact (hKeep _ (by simp [StableIndex])).trans h.left_end
  · rw [hKeep _ (by simp [StableIndex]),h.right_end]
    simp only [List.length_cons]
    omega
  · rw [hKeep _ (by simp [StableIndex]),h.total]
    simp only [List.length_cons]
    omega
  · rw [hMem]
    exact hNewL
  · rw [hMem]
    exact hNewR

end NLAFastL1RecordMergeData
end
