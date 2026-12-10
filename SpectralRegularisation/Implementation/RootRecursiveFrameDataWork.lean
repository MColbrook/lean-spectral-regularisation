module

public import SpectralRegularisation.Implementation.NaturalStackFramesWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Actual fixed-arity parent caching for root recursion. Every unused saved
slot is explicitly zeroed, so later word-decoder costs cannot depend on
uninitialized machine registers. The old charged push/pop programs are reused.
The enclosing recursive root program is a separate composition obligation. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveFrames
open DeterministicSpectralRegularisation NLANaturalIndexCode

def parentAssignments : List Assignment := [
  .literal 33310 0,.add 33300 0 33310,.add 33301 4500 33310,
  .add 33302 15 33310,.add 33303 17 33310,.add 33304 5 33310,.add 33305 33000 33310]

def ParentCache (m b source arena top phase : ℕ) (s : MachineState) : Prop :=
  s.indices 33300=m ∧ s.indices 33301=b ∧ s.indices 33302=source ∧
    s.indices 33303=arena ∧ s.indices 33304=top ∧ s.indices 33305=phase ∧ s.indices 33310=0

def captureAssignments : List Assignment := [
  .add 33306 15 33310,.add 33307 17 33310,.add 33308 4501 33310,
  .add 33309 197 33310,.add 33311 1 33310,
  .add 8 33300 33310,.add 9 33301 33310,.add 10 33302 33310,.add 11 33303 33310,
  .add 12 33304 33310,.add 13 33305 33310,.add 14 33309 33310,.add 15 33311 33310,
  .add 16 33306 33310,.add 17 33307 33310,.add 18 33308 33310,
  .literal 19 0,.literal 20 0,.literal 21 0,.literal 22 0,.literal 23 0,.add 5 33307 33310]

def savedWords (m b source arena top phase B d childSource childArena request : ℕ) : List ℕ :=
  [m,b,source,arena,top,phase,B,d,childSource,childArena,request,0,0,0,0,0]

theorem assignment_lengths : parentAssignments.length=7 ∧ captureAssignments.length=22 := by decide

theorem savedWords_length (m b source arena top phase B d childSource childArena request : ℕ) :
    (savedWords m b source arena top phase B d childSource childArena request).length=16 := rfl

theorem parent_cache (s : MachineState) :
    ParentCache (s.indices 0) (s.indices 4500) (s.indices 15) (s.indices 17)
      (s.indices 5) (s.indices 33000) (run parentAssignments s) := by
  simp [ParentCache,parentAssignments,run,applyAssignment,value,destination]

theorem parent_cache_transfer (m b source arena top phase : ℕ) (s t : MachineState)
    (h : ParentCache m b source arena top phase s)
    (hi : ∀ i ∈ [33300,33301,33302,33303,33304,33305,33310],t.indices i=s.indices i) :
    ParentCache m b source arena top phase t := by
  rcases h with ⟨hM,hB,hS,hA,hT,hP,hZ⟩
  exact ⟨(hi _ (by simp)).trans hM,(hi _ (by simp)).trans hB,
    (hi _ (by simp)).trans hS,(hi _ (by simp)).trans hA,
    (hi _ (by simp)).trans hT,(hi _ (by simp)).trans hP,(hi _ (by simp)).trans hZ⟩

theorem capture_words (m b source arena top phase B d childSource childArena request : ℕ)
    (s : MachineState) (h : ParentCache m b source arena top phase s)
    (hD : s.indices 1=d) (hSource : s.indices 15=childSource)
    (hArena : s.indices 17=childArena) (hB : s.indices 197=B) (hRequest : s.indices 4501=request) :
    ∀ i < 16,(run captureAssignments s).indices (8+i)=
      (savedWords m b source arena top phase B d childSource childArena request).getD i 0 := by
  rcases h with ⟨hM,hBits,hS,hA,hT,hP,hZ⟩
  intro i hi
  interval_cases i <;>
    simp [captureAssignments,run,applyAssignment,value,destination,savedWords,
      hM,hBits,hS,hA,hT,hP,hZ,hD,hSource,hArena,hB,hRequest]

theorem capture_pointer (m b source arena top phase : ℕ) (s : MachineState)
    (h : ParentCache m b source arena top phase s) :
    (run captureAssignments s).indices 5=s.indices 17 := by
  rcases h with ⟨_,_,_,_,_,_,hZ⟩
  simp [captureAssignments,run,applyAssignment,value,destination,hZ]

theorem capture_parent_cache (m b source arena top phase : ℕ) (s : MachineState)
    (h : ParentCache m b source arena top phase s) :
    ParentCache m b source arena top phase (run captureAssignments s) := by
  rcases h with ⟨hM,hBits,hS,hA,hT,hP,hZ⟩
  simp [ParentCache,captureAssignments,run,applyAssignment,value,destination,
    hM,hBits,hS,hA,hT,hP,hZ]

theorem assignments_index_frame (args : List Assignment)
    (hArgs : args=parentAssignments ∨ args=captureAssignments) (s : MachineState)
    (i : ℕ) (hi : 40000 ≤ i) : (run args s).indices i=s.indices i := by
  apply run_index_outside
  rcases hArgs with rfl|rfl <;> simp [parentAssignments,captureAssignments,destination] <;> omega

end NLARootRecursiveFrames
end
