module

public import SpectralRegularisation.Implementation.RootTerminalGatherWork
public import SpectralRegularisation.Implementation.RootBatchQRSignOriginalLabelWork
public import SpectralRegularisation.Implementation.RootBatchMatrixPlaneSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootTerminalNominal

def signOriginalMatrixPort (side : Bool):ℕ:=if side then 120002 else 120003
def signGatherCoordinate (side : Bool) (n label j : ℕ):ℕ:=if side then j*n+label else label*n+j
def signGatherOrigin (a : MachineState) (side : Bool) : ℕ:=
  a.indices (signOriginalMatrixPort side)+2*(if side then a.indices 1 else a.indices 1*a.indices 179000)
def signGatherStride (a : MachineState) (side : Bool):ℕ:=if side then a.indices 179000 else 1
def signGatherDest (a : MachineState):ℕ:=a.indices 179031+2*(a.indices 179011*a.indices 179000)
def signGatherArgs (side : Bool):List Assignment:=[.literal 179040 0,.literal 179041 2,.add 129000 179000 179040,
  (if side then .add 179042 1 179040 else .mul 179042 1 179000),.mul 179042 179042 179041,
  .add 129001 (signOriginalMatrixPort side) 179042,(if side then .add 129004 179000 179040 else .literal 129004 1),
  .mul 179042 179011 179000,.mul 179042 179042 179041,.add 129002 179031 179042]
def signOriginalGather (side : Bool):=sequenceProgram (program (signGatherArgs side)) gatherProgram

theorem sign_original_gather (a : MachineState) (pc : a.pc=0) (side : Bool) (n : ℕ)
    (dim : a.indices 179000=n) (npos : 0<n)
    (sep : signGatherOrigin a side+n*(2*signGatherStride a side)≤signGatherDest a) :
    ∃ t f,execute (signOriginalGather side) t a=some f ∧ Halted (signOriginalGather side) f ∧ t≤28*n+44 ∧
      (∀ j<n,NLAPolynomialDegree.readComplex f.memory (signGatherDest a) j=
        NLAPolynomialDegree.readComplex a.memory (a.indices (signOriginalMatrixPort side)) (signGatherCoordinate side n (a.indices 1) j)) ∧
      (∀ x,x<signGatherDest a ∨ signGatherDest a+2*n≤x → f.memory x=a.memory x) ∧
      (∀ k,179000≤k → k≠179040 → k≠179041 → k≠179042 → f.indices k=a.indices k) ∧
      ∀ k,179000≤k → f.registers k=a.registers k:=by
  obtain ⟨prep,hp,_⟩:=NLANaturalIndexCode.program_correct (signGatherArgs side) a pc
  let c:={run (signGatherArgs side) a with pc:=0}
  have cfg : c.indices 129000=n ∧ c.indices 129001=signGatherOrigin a side ∧ c.indices 129004=signGatherStride a side ∧ c.indices 129002=signGatherDest a:=by
    cases side <;> simp [c,signGatherArgs,signGatherOrigin,signGatherStride,signGatherDest,signOriginalMatrixPort,run,applyAssignment,destination,value,dim,Nat.mul_comm]
  obtain ⟨kn,src,st,dst⟩:=cfg
  have w : 1≤signGatherStride a side:=by cases side <;> simp [signGatherStride,dim] <;> omega
  obtain ⟨t,f,go,hh,ct,words,fr,idx,re⟩:=NLARootTerminalNominal.gather_correct c rfl (by rwa [st]) (by rwa [kn,src,st,dst])
  rw [kn] at ct words fr
  rw [src,st,dst] at words
  rw [dst] at fr
  have len : (signGatherArgs side).length=10:=rfl
  have mem : c.memory=a.memory:=run_memory _ _
  rw [mem] at words fr
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hp go,halted_sequence _ _ _ hh,by rw [len];omega,?_,fr,?_,?_⟩
  · intro j hj;change NLAPolynomialDegree.readComplex f.memory _ j=_
    rw [words j hj]
    apply Complex.ext <;> cases side <;> simp only [signGatherOrigin,signGatherStride,signGatherCoordinate,signOriginalMatrixPort,NLAPolynomialDegree.readComplex,dim,ite_true,ite_false,Bool.false_eq_true,Nat.mul_one] <;> congr 1 <;> ring
  · intro k hk h0 h1 h2;apply (idx k (by omega)).trans
    cases side <;> simp only [c,signGatherArgs,run,applyAssignment,destination,value,ite_true,ite_false,Bool.false_eq_true] <;>
      repeat rw [Function.update_of_ne (by omega)]
  · intro k hk;exact (re k (by omega)).trans (congrFun (run_reals (signGatherArgs side) a) k)
end NLARootBatch.Packed
end
