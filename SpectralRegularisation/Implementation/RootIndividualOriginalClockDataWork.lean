module

public import SpectralRegularisation.Implementation.RootIndividualExactFrontierWork
public import SpectralRegularisation.Implementation.RootIndividualPackedSourceWork
public import SpectralRegularisation.Implementation.RootAdoptionRootFramesWork

@[expose] public section

/-! Eliminate the packed-state argument from the root clock. Its
dimension, width, precision level and live frontier are all calculated
from the incoming branch rather than supplied by a caller. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootFirstIndividualUpdate NLARootIndividualCoordinateCall
open scoped Matrix.Norms.L2Operator

def packedFrontier (q R n directionFront : ℕ) :=
  let early:=NLARootFirstIndividualPencil.liveEnd n (directionFront+2*(n*n))
  singleEnd q R n (singleEnd q R n early)+2*n+2*n+4

def rootCharge (n L front : ℕ) : ℝ :=
  let arena:=NLARootCirclePreparationProgram.workspaceEnd 2 n (front+2*(n+1))
  let bits:=2*NLALocalIterationRootPrecisionProgram.requestedBits n L
  (NLAFFTClientReferencePencilLog.interpolationBound n 1:ℝ)+
    (NLARootCirclePreparationExecution.preparationClock 2 n:ℝ)+
    NLARootRecursionLogBudget.rootCoefficient*NLARootRecursionPositiveMass.weight n*
      (NLARootRecursionLogSize.inputLog n bits arena:ℝ)^12+11*(n:ℝ)+77+64+17

theorem root_charge (g : MachineState) (n L front : ℕ) (dim : g.indices 0=n) (k : g.indices 1=1)
    (lv : g.indices 91010=L) (fr : g.indices 31=front) :
    NLARootAdoptionRoot.timeBudget {g with pc:=0}=rootCharge n L front := by
  let s:=NLARootAdoptionPrecisionProgram.prepared {g with pc:=0}
  have nd : NLALocalIterationStoredReference.order s=n:=(NLARootAdoptionRootFrames.prepared_index g 0 (by decide) (by decide)).trans dim
  have wd : NLALocalIterationStoredReference.width s=1:=(NLARootAdoptionRootFrames.prepared_index g 1 (by decide) (by decide)).trans k
  have fd : NLALocalIterationStoredReference.frontier s=front:=(NLARootAdoptionRootFrames.prepared_index g 31 (by decide) (by decide)).trans fr
  have bd : NLALocalIterationStoredReference.bits s=2*NLALocalIterationRootPrecisionProgram.requestedBits n L := by
    have v:=NLARootAdoptionPrecisionProgram.prepared_bits {g with pc:=0}
    change NLALocalIterationStoredReference.bits s=2*NLALocalIterationRootPrecisionProgram.requestedBits (g.indices 0) (g.indices 91010) at v
    rw [dim,lv] at v;exact v
  change NLALocalIterationCharpolyRootProgram.timeBudget s+17=_
  simp only [NLALocalIterationCharpolyRootProgram.timeBudget,NLALocalIterationCharpolyRootProgram.rootArena,
    nd,wd,fd,bd,rootCharge]

theorem exact_packed_frontier {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {be : UniformBackend} {p : Parameters} {ticks arena Ab A j : ℕ} {A0 : CMatrix p.n} {δ : ℝ} {seed : Program}
    {sel dirs pi ini a b f : MachineState} {z : ℂ} {t : ℕ}
    (h : NLARootFirstIndividualPhase.Result be p.n A0 δ seed p sel dirs pi ini a ticks arena Ab A j z)
    (ex : execute (pairProgram sch) t {a with pc:=0}=some b) (hh : Halted (pairProgram sch) b)
    (cl : Columns p.n {b with pc:=0} f) : (packed f).indices 31=packedFrontier q R p.n (dirs.indices 31) := by
  obtain ⟨esp,_,us,vs,_,_⟩:=phase_inputs h
  have ep:=pair_end sch hq {a with pc:=0} rfl h.dimension h.reference.b_span esp us vs ex hh
  change b.indices 31=singleEnd q R p.n (singleEnd q R p.n (a.indices 31)) at ep
  have endp:=(packed_words f).2.2.2.2.2.2.2.2.2.2.1
  have fin : (packed f).indices 31=b.indices 31+2*p.n+2*p.n+4:=endp.trans cl.ending
  rw [fin,ep,h.frontier,h.prior.frontier,h.prior.prior.frontier]
  rfl

end NLARootIndividualReference
end
