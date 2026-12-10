module

public import SpectralRegularisation.Implementation.StructuredInverseDFSDescentWork
public import SpectralRegularisation.Implementation.LocalMetadataLogCostWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSReturnProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSDescent

structure ReturnInputs (w child cursor depth : ℕ) (s : MachineState) : Prop where
  width : s.indices 6004=w
  base_eq : s.indices 6003=child
  cursor_eq : s.indices 6005=cursor+3
  depth_eq : s.indices 6006=depth+1
  zero : s.indices 6010=0
  one : s.indices 6011=1
  two : s.indices 6012=2

def popArguments : List Assignment := [.literal 7 0,.add 5 6005 7,.add 6007 6003 7]

def restoreArguments : List Assignment := [
  .literal 7 0,.add 6005 5 7,.add 6000 8 7,.add 6001 9 7,.add 6002 10 7,.sub 6006 6006 6011,.literal 6003 0]

def recoverArguments : List Assignment := [.sub 6003 6007 6052]

def returnSources : List Program := [program popArguments,NLANaturalStackFrames.popProgram 3,
  program restoreArguments,program layoutArguments,program recoverArguments,program layoutArguments]

theorem pop_arguments_values (w child cursor depth : ℕ) (s : MachineState)
    (h : ReturnInputs w child cursor depth s) :
    let ready := run popArguments {s with pc:=0}
    ready.indices 5=cursor+3 ∧ ready.indices 6007=child ∧
      (∀ i, i≠6007 → 6000 ≤ i → ready.indices i=s.indices i) := by
  refine ⟨?_,?_,?_⟩
  · simp [popArguments,run,applyAssignment,value,destination,h.cursor_eq]
  · simp [popArguments,run,applyAssignment,value,destination,h.base_eq]
  · intro i hne hlo
    apply run_index_outside
    simp [popArguments,destination]
    omega

theorem restore_arguments_values (N n w child stage cursor depth : ℕ) (s : MachineState)
    (hWidth : s.indices 6004=w) (hDepth : s.indices 6006=depth+1)
    (hZero : s.indices 6010=0) (hOne : s.indices 6011=1) (hTwo : s.indices 6012=2)
    (hCursor : s.indices 5=cursor) (hN : s.indices 8=N) (hStage : s.indices 9=stage) (hn : s.indices 10=n)
    (hChild : s.indices 6007=child) :
    Controls N n w 0 stage cursor depth (run restoreArguments {s with pc:=0}) ∧
      (run restoreArguments {s with pc:=0}).indices 6007=child := by
  constructor
  · constructor
    · constructor
      all_goals simp [restoreArguments,run,applyAssignment,value,destination,hWidth,hZero,hTwo,hN,hn]
    · simp [restoreArguments,run,applyAssignment,value,destination,hStage]
    · simp [restoreArguments,run,applyAssignment,value,destination,hCursor]
    · simp [restoreArguments,run,applyAssignment,value,destination,hDepth,hOne]
    · simp [restoreArguments,run,applyAssignment,value,destination,hOne]
  · simp [restoreArguments,run,applyAssignment,value,destination,hChild]

theorem recover_arguments_values (N n w base stage cursor depth : ℕ) (s : MachineState)
    (h : Controls N n w 0 stage cursor depth s) (hCache : CacheValues N n w 0 s)
    (hChild : s.indices 6007=NLAStructuredInverseDFSLayout.childBase N n w base) :
    Controls N n w base stage cursor depth (run recoverArguments {s with pc:=0}) := by
  have hSpan := hCache (6052,nodeSpan N n w) (by simp [cachePairs])
  have hBase : (run recoverArguments {s with pc:=0}).indices 6003=base := by
    simp [recoverArguments,run,applyAssignment,value,destination,hChild,hSpan,childBase_eq_relative]
  constructor
  · constructor
    · simpa [recoverArguments,run,applyAssignment,value,destination] using h.dimension
    · simpa [recoverArguments,run,applyAssignment,value,destination] using h.half
    · simpa [recoverArguments,run,applyAssignment,value,destination] using h.width
    · exact hBase
    · simpa [recoverArguments,run,applyAssignment,value,destination] using h.zero
    · simpa [recoverArguments,run,applyAssignment,value,destination] using h.two
  · simpa [recoverArguments,run,applyAssignment,value,destination] using h.stage_eq
  · simpa [recoverArguments,run,applyAssignment,value,destination] using h.cursor_eq
  · simpa [recoverArguments,run,applyAssignment,value,destination] using h.depth_eq
  · simpa [recoverArguments,run,applyAssignment,value,destination] using h.one

theorem frame_decode_bound (N n stage : ℕ) (hHalf : n≤N) (hStage : stage≤2) :
    NLANaturalStackFrames.decodeWork [N,stage,n] ≤ 2*N+2 := by
  have hN := NLAUniformMatrixSchedulerTerms.clog_two_succ_le N
  have hn := NLAUniformMatrixSchedulerTerms.clog_two_succ_le n
  have hStage' := NLAUniformMatrixSchedulerTerms.clog_two_succ_le stage
  simp only [NLANaturalStackFrames.decodeWork]
  omega

end NLAStructuredInverseDFSReturnProgram
