module

public import SpectralRegularisation.Implementation.RootAssemblyMomentCommitBetaWork
public import SpectralRegularisation.Implementation.RootBatchMomentAllColumnsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open scoped BigOperators
def bumpMomentBeta:List Assignment:=[.literal 192431 1,.add 192405 192405 192431]
def momentBetaStep:=sequenceProgram allMomentColumns (program bumpMomentBeta)
def momentBlockFee (n q:ℕ)(labels positions:ℕ→ℕ):ℕ:=
  q*((∑i∈Finset.range n,(65+11*Nat.clog 2 (labels i+1)+11*Nat.clog 2 (positions i+1)))+18*n+111)+6

theorem run_moment_beta {a s:MachineState}{n q b:ℕ}{U X:ℕ→ℕ→ℂ}{labels positions:ℕ→ℕ}
    (hist:MomentBlockPrefix a n q U X b s)(small:b<q)(width:a.indices 192408=q)(positive:0<a.indices 192101)
    (rows:momentRowOffset a+q≤a.indices 192101)(cols:momentColOffset a+q≤a.indices 192101)
    (arena:a.indices 192100+2*(a.indices 192101)^2≤a.indices 31)
    (inputs:∀i,i<q → PairMomentOperands (momentColumnState (momentBetaState a b) i) n (U i) (X b) labels positions)
    (safe:∀i,i<q → PairMomentSourceSafe (momentColumnState (momentBetaState a b) i) n labels positions):
    ∃t f,execute momentBetaStep t {s with pc:=0}=some f ∧ Halted momentBetaStep f ∧
      t≤momentBlockFee n q labels positions ∧ MomentBlockPrefix a n q U X (b+1) f:=by
  let s0:MachineState:={s with pc:=0}
  have atS:MomentBlockPrefix a n q U X b s0:=hist.pc 0
  obtain ⟨w,dim,base,row,col⟩:=atS.headers
  have ord:momentRowOffset s0+q≤s0.indices 192101:=by rw [row,dim];exact rows
  have colOK:coarseMomentFeatureId s0<s0.indices 192101:=by rw [col,dim];omega
  have room:s0.indices 192100+2*(s0.indices 192101)^2≤s0.indices 31:=by
    rw [base,dim,atS.front];exact arena.trans (Nat.le_add_right _ _)
  have pair(i:ℕ)(hi:i<q):=atS.operands (inputs i hi) (safe i hi)
  obtain ⟨t,g,ex,hg,bill,full,old⟩:=write_all_moment_columns s0 rfl n q U (X b) labels positions
    (w.trans width) (dim.symm ▸ positive) ord colOK room (fun i hi=>(pair i hi).1) (fun i hi=>(pair i hi).2)
  let g0:MachineState:={g with pc:=0}
  let f:=relocateState allMomentColumns.length (run bumpMomentBeta g0)
  obtain ⟨add,hf,_⟩:=program_correct bumpMomentBeta g0 rfl
  have cnt:g0.indices 192405=b:=(full.indices _ (by decide +kernel) (by decide) (by decide)).trans atS.count
  have next:f.indices 192405=b+1:=by change (run bumpMomentBeta g0).indices 192405=b+1;simp [bumpMomentBeta,run,applyAssignment,destination,value,cnt]
  have preserved(k:ℕ)(u:k≠192405)(v:k≠192431):f.indices k=g.indices k:=by
    change (run bumpMomentBeta g0).indices k=g0.indices k;simp [bumpMomentBeta,run,applyAssignment,destination,value,Function.update_apply,u,v]
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ ex hg add,halted_sequence _ _ _ hf,?_,?_⟩
  · change t+1+2≤momentBlockFee n q labels positions;unfold momentBlockFee;omega
  · exact commit_moment_beta atS small rows cols arena full old next (run_memory _ _) (run_reals _ _) preserved
end NLARootBatch.MomentConstruction
end
