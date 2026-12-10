module

public import SpectralRegularisation.Implementation.RootBatchQRSignOriginalGatherWork
public import SpectralRegularisation.Implementation.RootBatchSelectedLeftAdjointWork
public import SpectralRegularisation.Implementation.RootBatchOpenSelectedSceneWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootTerminalNominal
def cofactorMatrixPort (left:Bool):ℕ:=if left then 113712 else 113711
def cofactorGatherCoordinate (left:Bool) (n w label j:ℕ):ℕ:=if left then label*w+j else j*n+label
def cofactorGatherOrigin (a:MachineState) (left:Bool):ℕ:=
  a.indices (cofactorMatrixPort left)+2*(if left then a.indices 184200*a.indices 143000 else a.indices 184200)
def cofactorGatherStride (a:MachineState) (left:Bool):ℕ:=if left then 1 else a.indices 177003
def cofactorGatherDest (a:MachineState) (left:Bool):ℕ:=a.indices (selectedPanel left)+2*(a.indices 143010*a.indices 143000)
def cofactorGatherArgs (side:Bool):List Assignment:=[.literal 184220 0,.literal 184221 2,.add 129000 143000 184220,
  (if side then .mul 184222 184200 143000 else .add 184222 184200 184220),.mul 184222 184222 184221,
  .add 129001 (cofactorMatrixPort side) 184222,(if side then .literal 129004 1 else .add 129004 177003 184220),
  .mul 184222 143010 143000,.mul 184222 184222 184221,.add 129002 (selectedPanel side) 184222]
def gatherSelectedCofactor (left:Bool):=sequenceProgram (program (cofactorGatherArgs left)) gatherProgram
theorem copy_actual_selected_cofactor (a:MachineState) (pc:a.pc=0) (side:Bool) (n w:ℕ)
    (dim:a.indices 143000=w) (sourceDim:a.indices 177003=n) (npos:0<n)
    (sep:cofactorGatherOrigin a side+w*(2*cofactorGatherStride a side)≤cofactorGatherDest a side):
    ∃ t f,execute (gatherSelectedCofactor side) t a=some f ∧ Halted (gatherSelectedCofactor side) f ∧ t≤28*w+44 ∧
      (∀ j<w,NLAPolynomialDegree.readComplex f.memory (cofactorGatherDest a side) j=
        NLAPolynomialDegree.readComplex a.memory (a.indices (cofactorMatrixPort side)) (cofactorGatherCoordinate side n w (a.indices 184200) j)) ∧
      (∀ x,x<cofactorGatherDest a side ∨ cofactorGatherDest a side+2*w≤x → f.memory x=a.memory x) ∧
      (∀ k,143000≤k → k≠184220 → k≠184221 → k≠184222 → f.indices k=a.indices k) ∧
      ∀ k,143000≤k → f.registers k=a.registers k:=by
  obtain ⟨prep,hp,_⟩:=NLANaturalIndexCode.program_correct (cofactorGatherArgs side) a pc
  let c:={run (cofactorGatherArgs side) a with pc:=0}
  have cfg : c.indices 129000=w ∧ c.indices 129001=cofactorGatherOrigin a side ∧ c.indices 129004=cofactorGatherStride a side ∧ c.indices 129002=cofactorGatherDest a side:=by
    cases side <;> simp [c,cofactorGatherArgs,cofactorGatherOrigin,cofactorGatherStride,cofactorGatherDest,cofactorMatrixPort,run,applyAssignment,destination,value,dim,Nat.mul_comm,sourceDim,selectedPanel]
  obtain ⟨kn,src,st,dst⟩:=cfg
  have w : 1≤cofactorGatherStride a side:=by cases side <;> simp [cofactorGatherStride,sourceDim] <;> omega
  obtain ⟨t,f,go,hh,ct,words,fr,idx,re⟩:=NLARootTerminalNominal.gather_correct c rfl (by rwa [st]) (by rwa [kn,src,st,dst])
  rw [kn] at ct words fr
  rw [src,st,dst] at words
  rw [dst] at fr
  have len : (cofactorGatherArgs side).length=10:=rfl
  have mem : c.memory=a.memory:=run_memory _ _
  rw [mem] at words fr
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hp go,halted_sequence _ _ _ hh,by rw [len];omega,?_,fr,?_,?_⟩
  · intro j hj;change NLAPolynomialDegree.readComplex f.memory _ j=_
    rw [words j hj]
    apply Complex.ext <;> cases side <;> simp only [cofactorGatherOrigin,cofactorGatherStride,cofactorGatherCoordinate,cofactorMatrixPort,NLAPolynomialDegree.readComplex,dim,sourceDim,ite_true,ite_false,Bool.false_eq_true,Nat.mul_one] <;> congr 1 <;> ring
  · intro k hk h0 h1 h2;apply (idx k (by omega)).trans
    cases side <;> simp only [c,cofactorGatherArgs,run,applyAssignment,destination,value,ite_true,ite_false,Bool.false_eq_true] <;>
      repeat rw [Function.update_of_ne (by omega)]
  · intro k hk;exact (re k (by omega)).trans (congrFun (run_reals (cofactorGatherArgs side) a) k)
end NLARootBatch.Packed
end

