module

public import SpectralRegularisation.Implementation.RootBatchPhysicalHeadSquaresWork
public import SpectralRegularisation.Implementation.RootBatchExactHeadSortedSourceWork
public import SpectralRegularisation.Implementation.RootBatchExactHeadOrientationInputWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootGeneralAuxiliaryProduct
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseTailData
def wPort (left:Bool):ℕ:=if left then 181211 else 181210
def targetPort (left:Bool):ℕ:=if left then 187413 else 113707
def headArguments (left:Bool):List Assignment:=[.literal 3 0,.literal 4 2,
 .add 0 187200 3,.add 1 (wPort left) 3,.add 2 185150 3,.add 15 (targetPort left) 3,.add 16 181231 3,
 .add 17 187412 3,.add 18 187414 3,.add 19 187416 3,.add 20 31 3,.mul 5 0 2,.mul 5 5 4,.add 21 20 5]
structure HeadOperands (left:Bool) {n w d:ℕ} (poles targets:Fin n→ℂ) (A:Matrix (Fin n) (Fin w) ℂ)
    (C:Matrix (Fin w) (Fin n) ℂ) (R:CMatrix n) (size:d≤n) (a:MachineState):Prop where
  dim:a.indices 187200=n
  width:a.indices (wPort left)=w
  cutoff:a.indices 185150=d
  nodes:vectorWords n a.memory (a.indices (targetPort left))=targets
  source:vectorWords n a.memory (a.indices 181231)=poles
  coefficients:rawMatrix a.memory (a.indices 187412) n w=C.transpose
  numerator:rawMatrix a.memory (a.indices 187414) w n=A.transpose
  triangle:rawMatrix a.memory (a.indices 187416) n d=(headRows R d size).transpose
  tn:a.indices (targetPort left)+2*n≤a.indices 31
  sn:a.indices 181231+2*n≤a.indices 31
  cs:a.indices 187412+2*(n*w)≤a.indices 31
  asrc:a.indices 187414+2*(w*n)≤a.indices 31
  tr:a.indices 187416+2*(n*d)≤a.indices 31
def measuredHead {q k:ℕ} (sch:NLAFixedRankMatrix.Scheme q k) (left:Bool):=sequenceProgram (program (headArguments left)) (headSquareProgram sch)
theorem exact_head_from_operands {q k n w d:ℕ} (sch:NLAFixedRankMatrix.Scheme q k) (hq:2≤q) (left:Bool)
    (poles targets:Fin n→ℂ) (A:Matrix (Fin n) (Fin w) ℂ) (C:Matrix (Fin w) (Fin n) ℂ) (R:CMatrix n) (size:d≤n)
    (pi:Function.Injective poles) (ti:Function.Injective targets) (apart:∀ i j,targets i≠poles j)
    (a:MachineState) (pc:a.pc=0) (data:HeadOperands left poles targets A C R size a):
    ∃ t f,execute (measuredHead sch left) t a=some f ∧ Halted (measuredHead sch left) f ∧
      t≤wholeClock 32 q k n w d (a.indices 31+2*(n*d))+n*(10*d+19)+27 ∧ f.indices 187403=a.indices 31+2*(n*d) ∧
      f.indices 31=a.indices 31+2*(n*d)+n ∧
      (∀ j:Fin n,f.memory (f.indices 187403+j.val)=headSquares n d R (coordinates poles targets A C) size j) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ (∀ k,51000≤k → k<187400 ∨ 187406<k → f.indices k=a.indices k):=by
  let c:={run (headArguments left) a with pc:=0}
  have args:Args n w d (a.indices (targetPort left)) (a.indices 181231) (a.indices 187412) (a.indices 187414)
      (a.indices 187416) (a.indices 31) (a.indices 31+2*(n*d)) c:=by
    have hw:=data.width
    cases left <;> simp only [wPort,↓reduceIte,Bool.false_eq_true] at hw <;> constructor <;>
      simp [c,headArguments,wPort,targetPort,run,applyAssignment,NLANaturalIndexCode.value,destination,data.dim,data.cutoff,hw,Nat.mul_comm]
  have src:NLACauchyDenseDomain.SourcesBefore n w d (a.indices (targetPort left)) (a.indices 181231) (a.indices 187412)
      (a.indices 187414) (a.indices 187416) (a.indices 31) (a.indices 31+2*(n*d)):=by
    constructor
    · exact data.tn.trans (by omega)
    · exact data.sn.trans (by omega)
    · rw [Nat.mul_assoc];exact data.cs.trans (by omega)
    · rw [Nat.mul_assoc];exact data.asrc.trans (by omega)
    · rw [Nat.mul_assoc];exact data.tr.trans (by omega)
    · rw [Nat.mul_assoc]
  have cm:c.memory=a.memory:=run_memory _ _
  obtain ⟨u,f,go,h,price,ptr,top,squares,frame,idx⟩:=exact_head_squares sch hq poles targets A C R size pi ti apart c rfl _ _ _ _ _ _ _ args src
    (cm.symm ▸ data.nodes) (cm.symm ▸ data.source) (cm.symm ▸ data.coefficients) (cm.symm ▸ data.numerator) (cm.symm ▸ data.triangle)
  obtain ⟨pre,hp,_⟩:=program_correct (headArguments left) a pc
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre hp go,halted_sequence _ _ _ h,?_,ptr,top,squares,?_,?_⟩
  · have len:(headArguments left).length=14:=rfl;omega
  · intro x hx;exact (frame x hx (by omega)).trans (congrFun cm x)
  · intro k hi range;apply (idx k hi range).trans
    change (run (headArguments left) a).indices k=a.indices k;apply run_index_outside
    cases left <;> simp [headArguments,destination] <;> omega
end NLARootBatch.ExactHead
end
