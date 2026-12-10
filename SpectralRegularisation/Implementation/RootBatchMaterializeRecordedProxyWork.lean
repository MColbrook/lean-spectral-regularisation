module

public import SpectralRegularisation.Implementation.RootBatchExecutedNominalProductWork
public import SpectralRegularisation.Implementation.RootBatchAddRecordedProxyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.Log.Nominal
open DeterministicSpectralRegularisation NLARootIndividualReference NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement
  NLAUniformThinProductRoot NLAFFTClientCauchyDenseCanonicalData
def materializeProxy {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):=sequenceProgram (multiplyRecorded sch) addOldProxy
theorem square_read_before {n base F:ℕ}{s t:ℕ→ℝ}(data:base+2*(n*n)≤F)(old:∀y,y < F → t y=s y):
    readMatrix t base n=readMatrix s base n:=by
  funext i j
  have bound:=rowMajor_lt n i.val j.val i.isLt j.isLt
  apply Complex.ext
  · exact old _ (by omega)
  · exact old _ (by omega)
theorem ordinary_proxy_word (n:ℕ)(a:MachineState):readMatrix a.memory (a.indices 118000) n=physicalE n a:=by
  funext i j
  change NLAMatrixBlockGather.complexWord a.memory (a.indices 118000) (n*i.val+j.val)=NLAPolynomialDegree.readComplex a.memory (a.indices 118000) (i.val*n+j.val)
  rw [Nat.mul_comm n i.val];rfl
theorem materialize_recorded_proxy {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {n k G:ℕ}(a:MachineState)(pc:a.pc=0)(dim:a.indices 130800=n)(count:a.indices 130802=k)(bank:a.indices 131202=G)
    (live:recordBase n G (k+1)≤a.indices 31)(prev:a.indices 118000+2*(n*n)≤a.indices 31):
    ∃ t f,execute (materializeProxy sch) t a=some f ∧ Halted (materializeProxy sch) f ∧
      t≤rootClock q w n k+18*(n*n)+k*(30*n+5)+52 ∧
      f.indices 187736=a.indices 31+4*(n*k)+2*(n*n) ∧ f.indices 31=f.indices 187736+2*(n*n) ∧
      readMatrix f.memory (f.indices 187736) n=proxyMatrix (physicalE n a) (recordBase n G 1) k a.memory ∧
      (∀ x,x < a.indices 31 → f.memory x=a.memory x) ∧
      (∀ x,1630≤x → (x < 187700 ∨ 187736 < x) → f.indices x=a.indices x) ∧
      ∀ x,9≤x → (x < 187721 ∨ 187727 < x) → f.registers x=a.registers x:=by
  obtain ⟨u,b,ex,hb,cost,ptr,top,prod,old,ix,re⟩:=multiply_recorded sch hq a pc dim count bank live
  let c:MachineState:={b with pc:=0}
  have n0:c.indices 130800=n:=(ix _ (by decide) (by decide)).trans dim
  have e0:c.indices 118000=a.indices 118000:=ix _ (by decide) (by decide)
  have up:a.indices 31≤b.indices 31:=by omega
  have oldE:c.indices 118000+2*(n*n)≤c.indices 31:=e0.symm ▸ prev.trans up
  obtain ⟨v,f,run,hf,time,pout,front,val,mem,idx,reg⟩:=add_original_proxy n c rfl n0 oldE top.ge
  have exactOld:readMatrix c.memory (c.indices 118000) n=physicalE n a:=by
    rw [e0];exact (square_read_before prev old).trans (ordinary_proxy_word n a)
  have plus:=proxy_from_nominal_factors (physicalE n a) G k a.memory
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hb run,halted_sequence _ _ _ hf,by omega,?_,?_,?_,?_,?_,?_⟩
  · change f.indices 187736=_;exact pout.trans (top.trans (congrArg (·+2*(n*n)) ptr))
  · change f.indices 31=f.indices 187736+2*(n*n);rw [pout];exact front
  · change readMatrix f.memory (f.indices 187736) n=_
    rw [val,exactOld,show readMatrix c.memory (c.indices 187734) n=_ from prod];exact plus.symm
  · intro x hx;exact (mem x (Or.inl (hx.trans_le up))).trans (old x hx)
  · intro x hi hx;exact (idx x (by omega) (by simp;omega)).trans (ix x hi (by omega))
  · intro x hi hx;exact (reg x (by omega)).trans (re x hi hx)
end NLARootBatch.Log.Nominal
end
