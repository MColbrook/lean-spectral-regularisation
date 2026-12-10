module

public import SpectralRegularisation.Implementation.FastL1TreePrefixMetadataWork
public import SpectralRegularisation.Implementation.FastL1TreePrefixBoundaryWork
public import SpectralRegularisation.Implementation.FastL1TreePrefixRouteWork

@[expose] public section

/-! Charged internal-node preparation. Stored empty/max-key words are
derived from the constructor's physical boundary invariant. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreePrefixInternalPrepare
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeShape
  NLAFastL1TreeParentLoopData NLAFastL1TreePrefixProgram NLAFastL1TreePrefixRoute
  NLAFastL1TreePrefixMetadata NLAFastL1TreePrefixMath NLAFastL1TreePrefixBoundary

def firstState (s : MachineState) : MachineState:=internalReady {s with pc:=7}
def boundaryState (s : MachineState) : MachineState:=leftBoundary {firstState s with pc:=15}

theorem first_execute (D treeBase q d row : ℕ) (qKey : ℝ) (s : MachineState)
    (hp : s.pc=6) (hP : Params D treeBase q qKey s)
    (hIndex : s.indices 114602=nodeIndex d row) (hd : d<D) (hr : row<2^d) :
    execute prefixProgram 8 s=some (firstState s) := by
  have hGuard : s.indices 114602<s.indices 114601:=by
    rw [hIndex,hP.limit]
    exact (internal_iff D d row hd.le hr).mpr hd
  rw [show 8=1+7 by omega,execute_add,guard_internal s hp hGuard,Option.bind_some]
  exact internal_ready_execute _ rfl hP.one hP.two hP.nine

theorem first_flag (D treeBase q d row h : ℕ) (qKey : ℝ) (xs : List Record) (s : MachineState)
    (hP : Params D treeBase q qKey s) (hIndex : s.indices 114602=nodeIndex d row)
    (hDepth : d+(h+1)=D) (hr : row<2^d) (hBound : Boundaries (2^D) xs treeBase 0 s.memory) :
    (firstState s).registers 15=(if (2*row)*2^h<xs.length then 1 else 0) := by
  have hFields:=boundary_fields D treeBase (d+1) (2*row) h xs s.memory
    (by omega) (child_rows d row hr).1 hBound
  simpa [firstState,internalReady,hP.base,hIndex,left_child] using hFields.1

theorem first_zero (s : MachineState) : (firstState s).registers 17=0:=by simp [firstState,internalReady]

theorem boundary_execute (D treeBase q d row h : ℕ) (qKey : ℝ) (xs : List Record) (s : MachineState)
    (hp : s.pc=6) (hP : Params D treeBase q qKey s) (hIndex : s.indices 114602=nodeIndex d row)
    (hDepth : d+(h+1)=D) (hr : row<2^d) (hBound : Boundaries (2^D) xs treeBase 0 s.memory)
    (hStart : (2*row)*2^h<xs.length) : execute prefixProgram 11 s=some (boundaryState s) := by
  have hPre:=first_execute D treeBase q d row qKey s hp hP hIndex (by omega) hr
  have hFlag : (firstState s).registers 15=1:=by
    rw [first_flag D treeBase q d row h qKey xs s hP hIndex hDepth hr hBound,if_pos hStart]
  have hBranch : execute prefixProgram 1 (firstState s)=some {firstState s with pc:=15}:=by
    simpa only [hFlag,zero_lt_one,if_true] using internal_flag (firstState s) rfl (first_zero s)
  rw [show 11=8+(1+2) by omega,execute_add,hPre,Option.bind_some,execute_add,hBranch,Option.bind_some]
  exact left_boundary_execute _ rfl hP.one

theorem boundary_max (D treeBase q d row h : ℕ) (qKey : ℝ) (xs : List Record) (s : MachineState)
    (hP : Params D treeBase q qKey s) (hIndex : s.indices 114602=nodeIndex d row)
    (hDepth : d+(h+1)=D) (hr : row<2^d) (hBound : Boundaries (2^D) xs treeBase 0 s.memory)
    (hStart : (2*row)*2^h<xs.length) :
    (boundaryState s).registers 16=key (xs.getD (lastRank xs (2*row) h) NLAFastL1TreeNodes.defaultRecord) := by
  have hFields:=boundary_fields D treeBase (d+1) (2*row) h xs s.memory
    (by omega) (child_rows d row hr).1 hBound
  simpa [boundaryState,leftBoundary,firstState,internalReady,hP.base,hIndex,left_child] using hFields.2 hStart

theorem boundary_values (D treeBase q d row : ℕ) (qKey : ℝ) (s : MachineState)
    (hP : Params D treeBase q qKey s) (hIndex : s.indices 114602=nodeIndex d row) :
    (boundaryState s).indices 114603=nodeIndex (d+1) (2*row) ∧
    (boundaryState s).indices 114604=nodeIndex (d+1) (2*row+1) ∧
    (boundaryState s).indices 114606=treeBase+9*nodeIndex (d+1) (2*row) ∧
    (boundaryState s).indices 114610=0 ∧ (boundaryState s).registers 7=(q:ℝ) ∧
    (boundaryState s).registers 14=qKey ∧
    (boundaryState s).registers 12=s.registers 12 ∧ (boundaryState s).registers 13=s.registers 13 ∧
    (boundaryState s).memory=s.memory := by
  simp [boundaryState,leftBoundary,firstState,internalReady,hP.base,hP.zero,hP.point_label,hP.point_key,
    hIndex,left_child,right_child]
  simp [nodeIndex,Nat.add_assoc]

end NLAFastL1TreePrefixInternalPrepare
end
