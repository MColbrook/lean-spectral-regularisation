module

public import SpectralRegularisation.Implementation.RealMergeMachineWork
public import SpectralRegularisation.Implementation.RealMergeMemoryWork

@[expose] public section

/-! Internal suffix invariant for the actual merge loop. The ordinary-input
root constructs it from the initial arrays and fixed setup. The invariant
does not assume the merged answer, a successful trace, or a time budget. -/
noncomputable section
set_option autoImplicit false
namespace NLARealMergeData
open DeterministicSpectralRegularisation NLARealMergeMachine NLARealMergeMemory

def MergeData (xs ys : List ℝ) (left right destination k : ℕ) (s : MachineState) : Prop :=
  s.indices 2=left ∧ s.indices 3=right ∧ s.indices 4=destination ∧
    s.indices 5=left+xs.length ∧ s.indices 6=right+ys.length ∧
    s.indices 7=k ∧ s.indices 8=k+xs.length+ys.length ∧ s.indices 9=1 ∧
    Reads s.memory left xs ∧ Reads s.memory right ys

def advanceLeft (s : MachineState) : MachineState :=
  {leftEmitted s with
    pc:=9
    indices:=Function.update (leftEmitted s).indices 7 (s.indices 7+1)}

def advanceRight (s : MachineState) : MachineState :=
  {rightEmitted s with
    pc:=9
    indices:=Function.update (rightEmitted s).indices 7 (s.indices 7+1)}

theorem data_loadedBoth (xs ys : List ℝ) (left right destination k : ℕ) (s : MachineState)
    (h : MergeData xs ys left right destination k s) :
    MergeData xs ys left right destination k (loadedBoth s) := by
  exact h

theorem data_advance_left (x : ℝ) (xs ys : List ℝ) (left right destination k : ℕ)
    (s : MachineState) (h : MergeData (x::xs) ys left right destination k s)
    (hSeparateL : destination+((x::xs).length+ys.length) ≤ left ∨ left+(x::xs).length ≤ destination)
    (hSeparateR : destination+((x::xs).length+ys.length) ≤ right ∨ right+ys.length ≤ destination) :
    MergeData xs ys (left+1) right (destination+1) (k+1) (advanceLeft s) := by
  rcases h with ⟨hL,hR,hD,hEL,hER,hK,hTotal,hOne,hReadL,hReadR⟩
  have hx : s.memory left=x:=reads_head _ _ _ _ hReadL
  have hTail:=reads_tail _ _ _ _ hReadL
  have hNewL:=reads_update s.memory (left+1) destination xs x hTail (by
    simp only [List.length_cons] at hSeparateL
    omega)
  have hNewR:=reads_update s.memory right destination ys x hReadR (by
    simp only [List.length_cons] at hSeparateR
    omega)
  have hMemory : (advanceLeft s).memory=Function.update s.memory destination x := by
    simp only [advanceLeft,leftEmitted,hD,hL,hx]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [advanceLeft,leftEmitted,hL]
  · simp [advanceLeft,leftEmitted,hR]
  · simp [advanceLeft,leftEmitted,hD]
  · simp only [advanceLeft,leftEmitted,Function.update_of_ne (by decide : (5:ℕ)≠7),
      Function.update_of_ne (by decide : (5:ℕ)≠4),Function.update_of_ne (by decide : (5:ℕ)≠2),hEL,List.length_cons]
    omega
  · simpa [advanceLeft,leftEmitted] using hER
  · simp [advanceLeft,hK]
  · simp only [advanceLeft,leftEmitted,Function.update_of_ne (by decide : (8:ℕ)≠7),
      Function.update_of_ne (by decide : (8:ℕ)≠4),Function.update_of_ne (by decide : (8:ℕ)≠2),hTotal,List.length_cons]
    omega
  · simpa [advanceLeft,leftEmitted] using hOne
  · rw [hMemory]
    exact hNewL
  · rw [hMemory]
    exact hNewR

theorem data_advance_right (y : ℝ) (xs ys : List ℝ) (left right destination k : ℕ)
    (s : MachineState) (h : MergeData xs (y::ys) left right destination k s)
    (hSeparateL : destination+(xs.length+(y::ys).length) ≤ left ∨ left+xs.length ≤ destination)
    (hSeparateR : destination+(xs.length+(y::ys).length) ≤ right ∨ right+(y::ys).length ≤ destination) :
    MergeData xs ys left (right+1) (destination+1) (k+1) (advanceRight s) := by
  rcases h with ⟨hL,hR,hD,hEL,hER,hK,hTotal,hOne,hReadL,hReadR⟩
  have hy : s.memory right=y:=reads_head _ _ _ _ hReadR
  have hTail:=reads_tail _ _ _ _ hReadR
  have hNewL:=reads_update s.memory left destination xs y hReadL (by
    simp only [List.length_cons] at hSeparateL
    omega)
  have hNewR:=reads_update s.memory (right+1) destination ys y hTail (by
    simp only [List.length_cons] at hSeparateR
    omega)
  have hMemory : (advanceRight s).memory=Function.update s.memory destination y := by
    simp only [advanceRight,rightEmitted,hD,hR,hy]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [advanceRight,rightEmitted,hL]
  · simp [advanceRight,rightEmitted,hR]
  · simp [advanceRight,rightEmitted,hD]
  · simpa [advanceRight,rightEmitted] using hEL
  · simp only [advanceRight,rightEmitted,Function.update_of_ne (by decide : (6:ℕ)≠7),
      Function.update_of_ne (by decide : (6:ℕ)≠4),Function.update_of_ne (by decide : (6:ℕ)≠3),hER,List.length_cons]
    omega
  · simp [advanceRight,hK]
  · simp only [advanceRight,rightEmitted,Function.update_of_ne (by decide : (8:ℕ)≠7),
      Function.update_of_ne (by decide : (8:ℕ)≠4),Function.update_of_ne (by decide : (8:ℕ)≠3),hTotal,List.length_cons]
    omega
  · simpa [advanceRight,rightEmitted] using hOne
  · rw [hMemory]
    exact hNewL
  · rw [hMemory]
    exact hNewR

end NLARealMergeData
end
