module

public import SpectralRegularisation.Implementation.RootTerminalCopyDirectionsWork
public import SpectralRegularisation.Implementation.RootTerminalTransposesWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsRestoreWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsThresholdWork

@[expose] public section

/-! The coordinate floors and all four matrix-vector products operate on
the actual terminal buffers. The two adjusted directions and both
nonzero reference-coordinate vectors remain in physical storage. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalAdjust
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLANaturalIndexCode
  NLAIndividualAllocatedDirectionsExecution NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState
  NLAMatrixMemoryRefinement NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment

def thresholdKernels := [NLAIndividualCoordinateThreshold.thresholdProgram,sigmaProgram]
def kernels := (((matrixKernels++bothCopies)++thresholdKernels)++coordinateTailSources)++[program restoreAssignments]
def endPc := (kernels.map List.length).sum
def adjustProgram := chainCode kernels 0 endPc++[.halt]

structure Adjusted (s f : MachineState) : Prop where
  persistent : Persistent s f
  dimension : f.indices 0=s.indices 0
  frontier : f.indices 31=memoryEnd s
  actual_left : readVector (s.indices 0) f.memory (f.indices 110014)=
    adjustedColumn (inputX s) (inputY s) (readVector (s.indices 0) s.memory (s.indices 129028))
  actual_right : readVector (s.indices 0) f.memory (f.indices 110015)=
    adjustedRow (inputX s) (inputY s) (readVector (s.indices 0) s.memory (s.indices 129029))
  ref_left : readVector (s.indices 0) f.memory (f.indices 110012)=
    fun i=>coordinateFloor (threshold (inputX s) (inputY s))
      ((inputY s).mulVec (readVector (s.indices 0) s.memory (s.indices 129028)) i)
  ref_right : readVector (s.indices 0) f.memory (f.indices 110013)=
    fun i=>coordinateFloor (threshold (inputX s) (inputY s))
      (Matrix.vecMul (readVector (s.indices 0) s.memory (s.indices 129029)) (inputX s) i)

theorem adjust_correct (s : MachineState) (pc : s.pc=0) (hn : 1 ≤ s.indices 0)
    (hX : s.indices 110001+2*(s.indices 0*s.indices 0) ≤ s.indices 31)
    (hW : s.indices 110002+2*(s.indices 0*s.indices 0) ≤ s.indices 31)
    (hL : s.indices 129028+2*s.indices 0 ≤ s.indices 31) (hR : s.indices 129029+2*s.indices 0 ≤ s.indices 31) :
    ∃ t f,execute adjustProgram t s=some f ∧ Halted adjustProgram f ∧
      t ≤ headerAssignments.length+500*(s.indices 0+1)^2 ∧ Adjusted s f := by
  let n:=s.indices 0
  obtain ⟨m,x,ex,cx,px,xt,yt⟩:=stored_transposes s hn hX hW
  obtain ⟨c,v,ev,cv,pv,left,right,mv⟩:=copy_both px hL hR
  let hold (base : ℕ) (safe : base+2*(n*n) ≤ vectorBase s 0) :=
    matrix_prefix n base (vectorBase s 0) x.memory v.memory safe mv
  have vx:= (hold (xtBase s) (xt_before_vector s 0)).trans xt
  have vy:= (hold (ytBase s) (yt_before_vector s 0)).trans yt
  obtain ⟨q,eq,pq,th,one,_,qm⟩:=threshold_stage pv hn
  rw [pv.input_matrix 110001 (by simp) hX,pv.input_matrix 110002 (by simp) hW] at th
  have qx : readMatrix q.memory (xtBase s) n=(inputX s).transpose:=qm ▸ vx
  have qy : readMatrix q.memory (ytBase s) n=(inputY s).transpose:=qm ▸ vy
  obtain ⟨d,ed,pd,u,w,aa,bb,_,_⟩:=coordinate_tail pq hX hW qx qy th one
  obtain ⟨f,ef,pf,dim,_,_,front,fm,_⟩:=restore_stage pd
  rw [qm,left] at u aa
  rw [qm,right] at w bb
  have xv:=NLARootSeedTriangularJoin.chain_append ex _ _ _ ev
  have xq:=NLARootSeedTriangularJoin.chain_append xv _ _ _ eq
  have xd:=NLARootSeedTriangularJoin.chain_append xq _ _ _ ed
  have xf:=NLARootSeedTriangularJoin.chain_append xd _ _ _ ef
  have ee:=NLARootChargedChainEndpoint.chain_executes kernels endPc (by simp [kernels]) s f _ pc xf
  have halted : Halted adjustProgram {f with pc:=endPc} := by
    have hh:=instruction_at_prefix (chainCode kernels 0 endPc) [] .halt
    rw [chainCode_length] at hh
    simpa only [Halted,adjustProgram,endPc] using hh
  refine ⟨_,_,ee,halted,?_,?_,dim,front,?_,?_,?_,?_⟩
  · change m ≤ headerAssignments.length+2*n*(11*n+21)+45 at cx
    change c ≤ 24*n+22 at cv
    change m+c+(20*n^2+21)+(4*((19+n*(1*(18*n+24)+8))+7)+2*(17*n+10))+24 ≤ headerAssignments.length+500*(n+1)^2
    nlinarith only [cx,cv,Nat.zero_le n,Nat.zero_le (n*n)]
  · exact pf.pc_transfer _
  · change readVector n f.memory (f.indices 110014)=_
    have ptr : f.indices 110014=vectorBase s 4 := pf.parameters.vector_base (4 : Fin 6)
    rw [fm,ptr];exact u
  · change readVector n f.memory (f.indices 110015)=_
    have ptr : f.indices 110015=vectorBase s 5 := pf.parameters.vector_base (5 : Fin 6)
    rw [fm,ptr];exact w
  · change readVector n f.memory (f.indices 110012)=_
    have ptr : f.indices 110012=vectorBase s 2 := pf.parameters.vector_base (2 : Fin 6)
    rw [fm,ptr];exact aa
  · change readVector n f.memory (f.indices 110013)=_
    have ptr : f.indices 110013=vectorBase s 3 := pf.parameters.vector_base (3 : Fin 6)
    rw [fm,ptr];exact bb
end NLARootTerminalAdjust
end
