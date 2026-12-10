module

public import SpectralRegularisation.Implementation.RootFactorFrameProgramWork
public import SpectralRegularisation.Implementation.RootDerivativeReturnProgramWork

@[expose] public section

/-! Actual factor-child return: remember the result before decoding the
compact frame, restore its two centre words, and rebuild all parent and child
pointers. The same saved frame is reused for both factor children. The checked
natural decoder, stack pop and real-word restore are attributed reuse. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFactorReturn
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootRecursiveFrames
  NLAUniformMatrixScheduler

def returnWords (m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag : ℕ) : List ℕ :=
  [m,b,source,arena,top,phase,B,k,inner,outer,firstRoots,firstFront,Fo,Go,tag,0]

def rebuildAssignments : List Assignment := [
  .literal 33310 0,.add 33510 5 33310,
  .add 33300 8 33310,.add 33301 9 33310,.add 33302 10 33310,
  .add 33303 11 33310,.add 33304 12 33310,.add 33305 13 33310,.add 33309 14 33310,
  .add 32009 15 33310,.add 33511 16 33310,.add 33512 17 33310,
  .add 33520 18 33310,.add 33521 19 33310,
  .add 32040 20 33310,.add 32041 21 33310,.add 32011 22 33310,
  .add 0 33300 33310,.add 15 33302 33310,.add 4500 33301 33310,.add 33000 33305 33310,
  .add 18 33200 33310,.add 19 33201 33310,.add 20 33202 33310,.add 17 33202 33310,
  .add 32000 33300 33310,.add 32002 33302 33310,.add 32003 33202 33310,.add 32010 33301 33310]

def returnSources : List Program := [program NLARootDerivativeReturnProgram.rememberAssignments,
  restorePrecisionProgram,NLANaturalStackFrames.popProgram 16,program rebuildAssignments]

def returnProgram : Program := chainCode returnSources 0 384++[.halt]

def returnClock (values : List ℕ) : ℕ := 11*NLANaturalStackFrames.decodeWork values+240

theorem returnWords_length (m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag : ℕ) :
    (returnWords m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag).length=16 := rfl

theorem initial_frame_words (m b source arena top phase B k Fo Go tag : ℕ) :
    NLARootFactorFrame.savedWords m b source arena top phase B k Fo Go tag=
      returnWords m b source arena top phase B k 0 0 0 0 Fo Go tag := rfl

theorem rebuild_length : rebuildAssignments.length=29 := by decide

theorem return_source_size : (returnSources.map List.length).sum=384 := by
  simp [returnSources,program_length,NLARootDerivativeReturnProgram.rememberAssignments,rebuildAssignments,
    precisionProgram_lengths.2,NLANaturalStackFrames.popProgram_length]

theorem return_length : returnProgram.length=385 := by
  rw [returnProgram,List.length_append,chainCode_length,return_source_size]
  rfl

theorem return_halted (s : MachineState) (hpc : s.pc=384) : Halted returnProgram s := by
  have h:=instruction_at_prefix (chainCode returnSources 0 384) [] .halt
  rw [chainCode_length,return_source_size] at h
  simpa only [Halted,returnProgram,hpc] using h

structure Rebuilt (m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag base d roots front : ℕ)
    (s : MachineState) : Prop where
  parent_cache : ParentCache m b source arena top phase s
  precision_cache : s.indices 33309=B
  degree_arg : s.indices 0=m
  bit_arg : s.indices 4500=b
  source_arg : s.indices 15=source
  caller_phase : s.indices 33000=phase
  frame_base : s.indices 33510=base
  stack_top : s.indices 5=base
  inner_normal : s.indices 33511=inner
  outer_normal : s.indices 33512=outer
  first_roots : s.indices 33520=firstRoots
  first_front : s.indices 33521=firstFront
  inner_factor : s.indices 32040=Fo
  outer_factor : s.indices 32041=Go
  factor_count : s.indices 32009=k
  split_tag : s.indices 32011=tag
  child_count : s.indices 18=d
  child_roots : s.indices 19=roots
  child_front : s.indices 20=front
  fresh_arg : s.indices 17=front
  original_degree : s.indices 32000=m
  original_source : s.indices 32002=source
  recovery_front : s.indices 32003=front
  recovery_bits : s.indices 32010=b

theorem Rebuilt.pc_transfer
    {m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag base d roots front : ℕ}
    {s : MachineState} (h : Rebuilt m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag base d roots front s)
    (pc : ℕ) : Rebuilt m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag base d roots front {s with pc:=pc} := by
  exact ⟨h.parent_cache,h.precision_cache,h.degree_arg,h.bit_arg,h.source_arg,h.caller_phase,
    h.frame_base,h.stack_top,h.inner_normal,h.outer_normal,h.first_roots,h.first_front,
    h.inner_factor,h.outer_factor,h.factor_count,h.split_tag,h.child_count,h.child_roots,
    h.child_front,h.fresh_arg,h.original_degree,h.original_source,h.recovery_front,h.recovery_bits⟩

theorem rebuild_values (m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag base d roots front : ℕ)
    (s : MachineState)
    (hSlots : ∀ i<16,s.indices (8+i)=
      (returnWords m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag).getD i 0)
    (hBase : s.indices 5=base) (hD : s.indices 33200=d)
    (hRoots : s.indices 33201=roots) (hFront : s.indices 33202=front) :
    Rebuilt m b source arena top phase B k inner outer firstRoots firstFront Fo Go tag base d roots front (run rebuildAssignments s) := by
  have h0 : s.indices 8=m := by simpa [returnWords] using hSlots 0 (by decide)
  have h1 : s.indices 9=b := by simpa [returnWords] using hSlots 1 (by decide)
  have h2 : s.indices 10=source := by simpa [returnWords] using hSlots 2 (by decide)
  have h3 : s.indices 11=arena := by simpa [returnWords] using hSlots 3 (by decide)
  have h4 : s.indices 12=top := by simpa [returnWords] using hSlots 4 (by decide)
  have h5 : s.indices 13=phase := by simpa [returnWords] using hSlots 5 (by decide)
  have h6 : s.indices 14=B := by simpa [returnWords] using hSlots 6 (by decide)
  have h7 : s.indices 15=k := by simpa [returnWords] using hSlots 7 (by decide)
  have h8 : s.indices 16=inner := by simpa [returnWords] using hSlots 8 (by decide)
  have h9 : s.indices 17=outer := by simpa [returnWords] using hSlots 9 (by decide)
  have h10 : s.indices 18=firstRoots := by simpa [returnWords] using hSlots 10 (by decide)
  have h11 : s.indices 19=firstFront := by simpa [returnWords] using hSlots 11 (by decide)
  have h12 : s.indices 20=Fo := by simpa [returnWords] using hSlots 12 (by decide)
  have h13 : s.indices 21=Go := by simpa [returnWords] using hSlots 13 (by decide)
  have h14 : s.indices 22=tag := by simpa [returnWords] using hSlots 14 (by decide)
  constructor <;> simp [ParentCache,rebuildAssignments,run,applyAssignment,value,destination,
    h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,hBase,hD,hRoots,hFront]

theorem rebuild_high_frame (s : MachineState) (i : ℕ) (hi : 40000 ≤ i) :
    (run rebuildAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [rebuildAssignments,destination]
  omega

end NLARootFactorReturn
end
