module

public import SpectralRegularisation.Implementation.RootAssemblyActualTrialDeltaWork
public import SpectralRegularisation.Implementation.RootAssemblyActualTrialAdditionWork
public import SpectralRegularisation.Implementation.RootAssemblyActualTrialSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.ActualTrial
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAResolventTrueVectors
  NLAFFTClientCauchyDenseCanonicalData NLARootInitialCandidateFrames NLAMatrixMemoryRefinement NLAThinTileInputs
theorem actual_read_left (a:MachineState) (base n l:ℕ):readLeft a.memory base n l=rawMatrix a.memory base n l:=by
  ext i j;simp [readLeft,rawMatrix,NLARectangularTileGeometry.readCell,NLARectangularTileGeometry.address,NLAPolynomialDegree.readComplex,Nat.mul_comm]
theorem actual_read_right (a:MachineState) (base n l:ℕ):readRight a.memory base n l=rawMatrix a.memory base l n:=by
  ext i j;simp [readRight,rawMatrix,NLARectangularTileGeometry.readCell,NLARectangularTileGeometry.address,NLAPolynomialDegree.readComplex,Nat.mul_comm]

def finishTrial {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):=sequenceProgram (actualDelta sch) addOldTrial
theorem finish_trial {q w n r l:ℕ} (sch:NLAFixedRankMatrix.Scheme q w) (hq:2≤q) {D:SourceData n r l}
    (a:MachineState)(pc:a.pc=0)(data:OrdinarySource D a)
    (L:StoredMatrix (D.X₀*(D.Q*D.F)) 193003 a) (R:StoredMatrix (D.Sᴴ*D.W₀) 193004 a) :
    ∃ t f,execute (finishTrial sch) t a=some f ∧ Halted (finishTrial sch) f ∧
      t ≤ NLAUniformThinProductRoot.rootClock q w n l+18*(n*n)+31 ∧
      f.indices 193006=a.indices 31+2*(n*n) ∧ f.indices 31=a.indices 31+4*(n*n) ∧
      StoredMatrix D.B 193006 f ∧ (∀ z, z < a.indices 31 → f.memory z=a.memory z) ∧
      (∀ i, 1630 ≤ i → i∉[193005,193006,193033,193034] → f.indices i=a.indices i) ∧
      ∀ i, 9 ≤ i → f.registers i=a.registers i := by
  obtain ⟨u,b,ex,hb,cost,ptr,top,prod,mem,ix,re⟩:=actual_delta sch hq a pc
  have nn:=data.dim
  have ll:=data.leftRank
  simp only [nn,ll] at top cost
  have up:a.indices 31≤b.indices 31:=by omega
  let c:MachineState:={b with pc:=0}
  have dim:c.indices 180000=n:=(ix _ (by decide) (by decide)).trans nn
  have oldB:StoredMatrix (D.X₀*diagonal D.eigenvals*D.W₀) 120001 c:=
    stored_matrix_transfer data.old (ix _ (by decide) (by decide)) up mem
  have live:c.indices 193005+2*(n*n)≤c.indices 31:=by change b.indices 193005+_≤b.indices 31;rw [ptr,top]
  have oldLive:=oldB.live
  rw [Nat.mul_assoc] at oldLive
  obtain ⟨v,f,run,hf,time,out,front,add,preserve,idx,reg⟩:=add_original_trial n c rfl dim oldLive live
  have product:readMatrix c.memory (c.indices 193005) n=(D.X₀*(D.Q*D.F))*(D.Sᴴ*D.W₀):=by
    change readMatrix b.memory (b.indices 193005) n=_
    rw [ptr,←L.words,←R.words,←actual_read_left,←actual_read_right]
    rw [←nn,←ll];exact prod
  have baseVal:readMatrix c.memory (c.indices 120001) n=D.X₀*diagonal D.eigenvals*D.W₀:=(raw_square _ _ _).symm.trans oldB.words
  have full:StoredMatrix D.B 193006 f:=by
    constructor
    · rw [out,front,Nat.mul_assoc]
    · exact (raw_square _ _ _).trans (add.trans (by rw [baseVal,product];exact NLARootBatch.FactoredPerturbation.actual_trial_matrix D _ rfl))
  let final:=relocateState (actualDelta sch).length f
  refine ⟨_,final,execute_sequence _ _ _ _ _ _ _ ex hb run,halted_sequence _ _ _ hf,by omega,out.trans top,?_,?_,?_,?_,?_⟩
  · change f.indices 31=_;change f.indices 31=b.indices 31+2*(n*n) at front;omega
  · exact {full with}
  · intro z hz;exact (preserve z (Or.inl (hz.trans_le up))).trans (mem z hz)
  · intro i hi skip;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at skip
    exact (idx i (by omega) (by simp;tauto)).trans (ix i hi (by simp;tauto))
  · intro i hi;exact (reg i (by omega)).trans (re i hi)
end NLARootBatch.ActualTrial
end
