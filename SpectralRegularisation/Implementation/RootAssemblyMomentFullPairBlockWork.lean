module

public import SpectralRegularisation.Implementation.RootAssemblyMomentBetaStepWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialPricedScanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 26000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Packed
open scoped BigOperators

def zeroMomentBeta:List Assignment:=[.literal 192405 0]
def writeMomentBlock:=sequenceProgram (program zeroMomentBeta) (Scan.code 192405 192408 momentBetaStep)

theorem write_full_moment_block (a:MachineState)(pc:a.pc=0)(n q:ℕ)(U X:ℕ→ℕ→ℂ)(labels positions:ℕ→ℕ)
    (width:a.indices 192408=q)(positive:0<a.indices 192101)
    (rows:momentRowOffset a+q≤a.indices 192101)(cols:momentColOffset a+q≤a.indices 192101)
    (arena:a.indices 192100+2*(a.indices 192101)^2≤a.indices 31)
    (inputs:∀b,b<q → ∀i,i<q → PairMomentOperands (momentColumnState (momentBetaState a b) i) n (U i) (X b) labels positions)
    (safe:∀b,b<q → ∀i,i<q → PairMomentSourceSafe (momentColumnState (momentBetaState a b) i) n labels positions):
    ∃t f,execute writeMomentBlock t a=some f ∧ Halted writeMomentBlock f ∧ t≤q*(momentBlockFee n q labels positions+2)+3 ∧
      MomentBlockPrefix a n q U X q f:=by
  let g:=run zeroMomentBeta a
  let I:=MomentBlockPrefix a n q U X
  obtain ⟨go,hg,_⟩:=program_correct zeroMomentBeta a pc
  have ix(k:ℕ)(ok:k≠192405):g.indices k=a.indices k:=by
    simp [g,zeroMomentBeta,run,applyAssignment,destination,value,Function.update_apply,ok]
  have start:I 0 g:=by
    refine ⟨?_,?_,?_,fun i _=>congrFun (run_reals _ _) i,fun i _ _=>congrFun (run_memory _ _) i,fun i _ _=>congrFun (run_memory _ _) i,?_⟩
    · simp [g,zeroMomentBeta,run,applyAssignment,destination,value]
    · simpa only [Nat.zero_mul,Nat.add_zero] using ix 31 (by decide)
    · intro i _ void;apply ix;intro bad;apply void;rw [bad];decide
    · intro i impossible;omega
  have each(b:ℕ)(s:MachineState)(lt:b<q)(atS:I b s)(_count:s.indices 192405=b)(_total:s.indices 192408=q):
      ∃t f,execute momentBetaStep t {s with pc:=0}=some f ∧ Halted momentBetaStep f ∧ t≤momentBlockFee n q labels positions ∧
        I (b+1) f ∧ f.indices 192405=b+1 ∧ f.indices 192408=q:=by
    obtain ⟨t,f,ex,hh,fee,next⟩:=run_moment_beta atS lt width positive rows cols arena (inputs b lt) (safe b lt)
    exact ⟨t,f,ex,hh,fee,next,next.count,(next.headers.1).trans width⟩
  obtain ⟨t,f,ex,hh,paid,last,_,_⟩:=scan_by_local_price 192405 192408 q momentBetaStep I (fun _=>momentBlockFee n q labels positions)
    each g start start.count ((ix _ (by decide)).trans width)
  let out:=relocateState (program zeroMomentBeta).length {f with pc:=Scan.finish momentBetaStep}
  have result:I q out:=⟨last.count,last.front,last.indices,last.registers,last.outside,last.retained,last.done⟩
  refine ⟨_,out,execute_sequence _ _ _ _ _ _ _ go hg ex,halted_sequence _ _ _ hh,?_,result⟩
  · have cap:t≤q*(momentBlockFee n q labels positions+2)+1:=by simpa using paid
    change 1+1+t≤_;omega
end NLARootBatch.MomentConstruction
end
