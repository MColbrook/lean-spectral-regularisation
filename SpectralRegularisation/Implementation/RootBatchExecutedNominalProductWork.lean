module

public import SpectralRegularisation.Implementation.RootBatchNominalRecordedArraysWork
public import SpectralRegularisation.Implementation.RootBatchFreshRecordedProductWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.Log.Nominal
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAMatrixMemoryRefinement
  NLAUniformThinProductProgram NLAUniformThinProductRoot NLAThinTileInputs
def multiplyRecorded {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):=sequenceProgram packNominal (freshProduct sch)
theorem multiply_recorded {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {n k G:ℕ}(a:MachineState)(pc:a.pc=0)(dim:a.indices 130800=n)(count:a.indices 130802=k)(bank:a.indices 131202=G)
    (live:recordBase n G (k+1)≤a.indices 31):
    ∃ t f,execute (multiplyRecorded sch) t a=some f ∧ Halted (multiplyRecorded sch) f ∧ t≤k*(30*n+5)+rootClock q w n k+34 ∧
      f.indices 187734=a.indices 31+4*(n*k) ∧ f.indices 31=f.indices 187734+2*(n*n) ∧
      readMatrix f.memory (f.indices 187734) n=weightedRecordedLeft (nominalBank n k G a.memory)*recordedRightMatrix (nominalBank n k G a.memory) ∧
      (∀ x,x < a.indices 31 → f.memory x=a.memory x) ∧
      (∀ x,1630≤x → (x < 187700 ∨ 187735 < x) → f.indices x=a.indices x) ∧
      ∀ x,9≤x → (x < 187721 ∨ 187727 < x) → f.registers x=a.registers x:=by
  obtain ⟨u,b,go,hb,cost,l,r,top,left,right,old,ix,re⟩:=form_nominal_arrays a pc dim count bank live
  let c:MachineState:={b with pc:=0}
  have cn:c.indices 130800=n:=(ix _ (by decide) (by decide)).trans dim
  have ck:c.indices 130802=k:=(ix _ (by decide) (by decide)).trans count
  obtain ⟨v,f,run,hf,cost2,output,front,mul,mem,idx,reg⟩:=fresh_product sch hq c rfl
  rw [cn,ck] at cost2 mul
  rw [cn] at front
  have L:readLeft c.memory (c.indices 187703) n k=weightedRecordedLeft (nominalBank n k G a.memory):=by
    funext i j
    exact left i j
  have R:readRight c.memory (c.indices 187704) n k=recordedRightMatrix (nominalBank n k G a.memory):=by
    funext j i
    exact right j i
  rw [L,R] at mul
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hb run,halted_sequence _ _ _ hf,by omega,output.trans top,?_,?_,?_,?_,?_⟩
  · change f.indices 31=f.indices 187734+2*(n*n);rw [output];exact front
  · change readMatrix f.memory (f.indices 187734) n=_;rw [output];exact mul
  · intro x hx;exact (mem x (hx.trans_le (show a.indices 31≤c.indices 31 by change _≤b.indices 31;rw [top];omega))).trans (old x (Or.inl hx))
  · intro x hi hx;exact (idx x hi (by simp;omega)).trans (ix x (by omega) (by omega))
  · intro x hi hx;exact (reg x hi).trans (re x hx)
end NLARootBatch.Log.Nominal
end
