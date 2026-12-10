module

public import SpectralRegularisation.Implementation.FastL1RecordMergeGuardWork
public import SpectralRegularisation.Implementation.FastL1RecordMergeWriteWork
public import SpectralRegularisation.Implementation.FastL1RecordCompareWork

@[expose] public section

/-! Every merge iteration executes the actual guards, lexicographic
comparison and complete three-word copy in at most thirty-two ticks. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RecordMergeCell
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1RecordMergeMachine NLAFastL1RecordMergeData NLAFastL1RecordMergeTransitions
  NLAFastL1RecordMergeGuard NLAFastL1RecordMergeWrite NLAFastL1RecordCompare

theorem right_only (y : Record) (ys : List Record) (left right destination k : ℕ)
    (s : MachineState) (hp : s.pc=12) (h : Data [] (y::ys) left right destination k s)
    (hSepL : destination+3*(0+(y::ys).length) ≤ left ∨ left+3*0 ≤ destination)
    (hSepR : destination+3*(0+(y::ys).length) ≤ right ∨ right+3*(y::ys).length ≤ destination) :
    ∃ ticks final,execute mergeProgram ticks s=some final ∧ ticks ≤ 32 ∧ final.pc=12 ∧
      Data [] ys left (right+3) (destination+3) (k+1) final ∧
      final.memory=writeRows s.memory destination [y] := by
  have hMore : s.indices 114336<s.indices 114335:=by
    rw [h.counter,h.total];simp only [List.length_nil,List.length_cons];omega
  have hLeft : s.indices 114333 ≤ s.indices 114330:=by
    rw [h.left_end,h.left];simp
  let b : MachineState:={s with pc:=32}
  have he:=right_only_execute s hp hMore hLeft
  have hb:=data_pc h 32
  have hf:=right_execute b rfl hb.one hb.zero hb.three
  refine ⟨16,afterRight b,?_,by decide,rfl,right_data y [] ys left right destination k b hb hSepL hSepR,?_⟩
  · rw [show (16:ℕ)=2+14 by decide,execute_add,he,Option.bind_some]
    exact hf
  · exact right_memory y [] ys left right destination k b hb hSepR

theorem left_only (x : Record) (xs : List Record) (left right destination k : ℕ)
    (s : MachineState) (hp : s.pc=12) (h : Data (x::xs) [] left right destination k s)
    (hSepL : destination+3*((x::xs).length+0) ≤ left ∨ left+3*(x::xs).length ≤ destination)
    (hSepR : destination+3*((x::xs).length+0) ≤ right ∨ right+3*0 ≤ destination) :
    ∃ ticks final,execute mergeProgram ticks s=some final ∧ ticks ≤ 32 ∧ final.pc=12 ∧
      Data xs [] (left+3) right (destination+3) (k+1) final ∧
      final.memory=writeRows s.memory destination [x] := by
  have hMore : s.indices 114336<s.indices 114335:=by
    rw [h.counter,h.total];simp only [List.length_nil,List.length_cons];omega
  have hLeft : s.indices 114330<s.indices 114333:=by
    rw [h.left_end,h.left];simp only [List.length_cons];omega
  have hRight : s.indices 114334 ≤ s.indices 114331:=by
    rw [h.right_end,h.right];simp
  let b : MachineState:={s with pc:=30}
  have he:=left_only_execute s hp hMore hLeft hRight
  have hb:=data_pc h 30
  have hf:=left_execute b rfl hb.one hb.zero hb.three
  refine ⟨17,afterLeft b,?_,by decide,rfl,left_data x xs [] left right destination k b hb hSepL hSepR,?_⟩
  · rw [show (17:ℕ)=3+14 by decide,execute_add,he,Option.bind_some]
    exact hf
  · exact left_memory x xs [] left right destination k b hb hSepL

theorem left_both (x y : Record) (xs ys : List Record) (left right destination k : ℕ)
    (s : MachineState) (hp : s.pc=12) (h : Data (x::xs) (y::ys) left right destination k s)
    (hSepL : destination+3*((x::xs).length+(y::ys).length) ≤ left ∨ left+3*(x::xs).length ≤ destination)
    (hSepR : destination+3*((x::xs).length+(y::ys).length) ≤ right ∨ right+3*(y::ys).length ≤ destination)
    (hxy : x ≤ y) :
    ∃ ticks final,execute mergeProgram ticks s=some final ∧ ticks ≤ 32 ∧ final.pc=12 ∧
      Data xs (y::ys) (left+3) right (destination+3) (k+1) final ∧
      final.memory=writeRows s.memory destination [x] := by
  have hMore : s.indices 114336<s.indices 114335:=by
    rw [h.counter,h.total];simp only [List.length_cons];omega
  have hLeft : s.indices 114330<s.indices 114333:=by
    rw [h.left_end,h.left];simp only [List.length_cons];omega
  have hRight : s.indices 114331<s.indices 114334:=by
    rw [h.right_end,h.right];simp only [List.length_cons];omega
  let b : MachineState:={s with pc:=15}
  have he:=both_execute s hp hMore hLeft hRight
  have hb:=data_pc h 15
  have hRowL : leftRow b=x:=by
    simpa [leftRow,b,h.left] using reads_head s.memory left x xs h.read_left
  have hRowR : rightRow b=y:=by
    simpa [rightRow,b,h.right] using reads_head s.memory right y ys h.read_right
  obtain ⟨t,c,hc,ht,hpc,hFrame⟩:=left_correct b rfl hb.one (by simpa only [hRowL,hRowR] using hxy)
  have hd:=data_comparison hb hFrame
  have hf:=left_execute c hpc hd.one hd.zero hd.three
  refine ⟨3+t+14,afterLeft c,?_,by omega,rfl,
    left_data x xs (y::ys) left right destination k c hd hSepL hSepR,?_⟩
  · rw [show 3+t+14=3+(t+14) by omega,execute_add,he,Option.bind_some,
      execute_add,hc,Option.bind_some]
    exact hf
  · rw [left_memory x xs (y::ys) left right destination k c hd hSepL,hFrame.memory]

theorem right_both (x y : Record) (xs ys : List Record) (left right destination k : ℕ)
    (s : MachineState) (hp : s.pc=12) (h : Data (x::xs) (y::ys) left right destination k s)
    (hSepL : destination+3*((x::xs).length+(y::ys).length) ≤ left ∨ left+3*(x::xs).length ≤ destination)
    (hSepR : destination+3*((x::xs).length+(y::ys).length) ≤ right ∨ right+3*(y::ys).length ≤ destination)
    (hxy : ¬x ≤ y) :
    ∃ ticks final,execute mergeProgram ticks s=some final ∧ ticks ≤ 32 ∧ final.pc=12 ∧
      Data (x::xs) ys left (right+3) (destination+3) (k+1) final ∧
      final.memory=writeRows s.memory destination [y] := by
  have hMore : s.indices 114336<s.indices 114335:=by
    rw [h.counter,h.total];simp only [List.length_cons];omega
  have hLeft : s.indices 114330<s.indices 114333:=by
    rw [h.left_end,h.left];simp only [List.length_cons];omega
  have hRight : s.indices 114331<s.indices 114334:=by
    rw [h.right_end,h.right];simp only [List.length_cons];omega
  let b : MachineState:={s with pc:=15}
  have he:=both_execute s hp hMore hLeft hRight
  have hb:=data_pc h 15
  have hRowL : leftRow b=x:=by
    simpa [leftRow,b,h.left] using reads_head s.memory left x xs h.read_left
  have hRowR : rightRow b=y:=by
    simpa [rightRow,b,h.right] using reads_head s.memory right y ys h.read_right
  obtain ⟨t,c,hc,ht,hpc,hFrame⟩:=right_correct b rfl hb.one (by simpa only [hRowL,hRowR] using hxy)
  have hd:=data_comparison hb hFrame
  have hf:=right_execute c hpc hd.one hd.zero hd.three
  refine ⟨3+t+14,afterRight c,?_,by omega,rfl,
    right_data y (x::xs) ys left right destination k c hd hSepL hSepR,?_⟩
  · rw [show 3+t+14=3+(t+14) by omega,execute_add,he,Option.bind_some,
      execute_add,hc,Option.bind_some]
    exact hf
  · rw [right_memory y (x::xs) ys left right destination k c hd hSepR,hFrame.memory]

end NLAFastL1RecordMergeCell
end
