module

public import SpectralRegularisation.Implementation.RootRecursiveRealFrameWork
public import SpectralRegularisation.Implementation.UniformMatrixSchedulerWork

@[expose] public section

/-! A fixed actual parent frame for factor recursion. All sixteen natural
slots are initialized; the original circle centre is stored as two real words
before either factor is normalized. The charged stack push, real-word store,
assignment interpreter and sequential compiler are attributed checked reuse.
This endpoint does not execute either recursive child call. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFactorFrame
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootRecursiveFrames
  NLAUniformMatrixScheduler

def captureAssignments : List Assignment := [
  .literal 33310 0,
  .add 8 33300 33310,.add 9 33301 33310,.add 10 33302 33310,.add 11 33303 33310,
  .add 12 33304 33310,.add 13 33305 33310,.add 14 33309 33310,.add 15 32009 33310,
  .literal 16 0,.literal 17 0,.literal 18 0,.literal 19 0,
  .add 20 32040 33310,.add 21 32041 33310,.add 22 32011 33310,.literal 23 0,
  .add 5 32044 33310,.add 33510 32044 33310]

def savedWords (m b source arena top phase B k Fo Go tag : ℕ) : List ℕ :=
  [m,b,source,arena,top,phase,B,k,0,0,0,0,Fo,Go,tag,0]

def saveCentreProgram : Program := [.copy 250 6100 1,.copy 251 6101 2,.halt]

def centreSaved (s : MachineState) : MachineState :=
  {s with pc:=2,registers:=Function.update (Function.update s.registers 250 (s.registers 6100)) 251 (s.registers 6101)}

def frameSources : List Program := [program captureAssignments,saveCentreProgram,
  NLANaturalStackFrames.pushProgram 16,NLARootRecursiveFrames.savePrecisionProgram]

def frameProgram : Program := chainCode frameSources 0 79++[.halt]

theorem capture_length : captureAssignments.length=19 := by decide

theorem savedWords_length (m b source arena top phase B k Fo Go tag : ℕ) :
    (savedWords m b source arena top phase B k Fo Go tag).length=16 := rfl

theorem frame_source_size : (frameSources.map List.length).sum=79 := by
  simp [frameSources,program_length,captureAssignments,saveCentreProgram,
    NLANaturalStackFrames.pushProgram_length,NLARootRecursiveFrames.precisionProgram_lengths.1]

theorem frame_length : frameProgram.length=80 := by
  rw [frameProgram,List.length_append,chainCode_length,frame_source_size]
  rfl

theorem frame_halted (s : MachineState) (hpc : s.pc=79) : Halted frameProgram s := by
  have h:=instruction_at_prefix (chainCode frameSources 0 79) [] .halt
  rw [chainCode_length,frame_source_size] at h
  simpa only [Halted,frameProgram,hpc] using h

theorem capture_words (m b source arena top phase B k Fo Go tag : ℕ) (s : MachineState)
    (h : ParentCache m b source arena top phase s) (hB : s.indices 33309=B)
    (hK : s.indices 32009=k) (hFo : s.indices 32040=Fo) (hGo : s.indices 32041=Go)
    (hTag : s.indices 32011=tag) :
    ∀ i < 16,(run captureAssignments s).indices (8+i)=
      (savedWords m b source arena top phase B k Fo Go tag).getD i 0 := by
  rcases h with ⟨hM,hBits,hSource,hArena,hTop,hPhase,hZero⟩
  intro i hi
  interval_cases i <;>
    simp [captureAssignments,run,applyAssignment,value,destination,savedWords,
      hM,hBits,hSource,hArena,hTop,hPhase,hB,hK,hFo,hGo,hTag]

theorem capture_pointers (s : MachineState) :
    (run captureAssignments s).indices 5=s.indices 32044 ∧
      (run captureAssignments s).indices 33510=s.indices 32044 := by
  simp [captureAssignments,run,applyAssignment,value,destination]

theorem capture_frame (s : MachineState) (i : ℕ)
    (hi : i∉[33310,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,5,33510]) :
    (run captureAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simpa [captureAssignments,destination] using hi

theorem centre_execute (s : MachineState) (hpc : s.pc=0) :
    execute saveCentreProgram 2 s=some (centreSaved s) ∧ Halted saveCentreProgram (centreSaved s) := by
  constructor
  · simp [execute,step,saveCentreProgram,centreSaved,hpc]
  · rfl

theorem centre_frame (s : MachineState) :
    (centreSaved s).memory=s.memory ∧ (centreSaved s).indices=s.indices ∧
      (∀ i,6200 ≤ i → (centreSaved s).registers i=s.registers i) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  simp [centreSaved,Function.update_of_ne (by omega : i≠250),
    Function.update_of_ne (by omega : i≠251)]

end NLARootFactorFrame
end
