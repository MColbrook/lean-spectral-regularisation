module

public import SpectralRegularisation.Implementation.RootAssemblyActualTrialLeftWork
public import SpectralRegularisation.Implementation.RootAssemblyActualTrialRightWork
public import SpectralRegularisation.Implementation.RootAssemblyActualTrialSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
namespace NLARootBatch.ActualTrial
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAResolventTrueVectors
  NLAFFTClientCauchyDenseCanonicalData
def basisFactors {q w : ℕ} (sch:NLAFixedRankMatrix.Scheme q w):=sequenceProgram (actualLeft sch) (actualRight sch)
theorem basis_factors {q w n r l:ℕ} (sch:NLAFixedRankMatrix.Scheme q w) (hq:2≤q) {D:SourceData n r l}
    (a:MachineState)(pc:a.pc=0)(data:OrdinarySource D a)
    (qf:StoredMatrix (D.Q*D.F) 184205 a) (sh:StoredMatrix D.Sᴴ 184103 a) :
    ∃ t f, execute (basisFactors sch) t a=some f ∧ Halted (basisFactors sch) f ∧
      t ≤ NLADenseSkinnyRoot.rootClock q w n l+NLASkinnyDenseProgram.rootClock q w n l+27 ∧
      f.indices 31=a.indices 31+4*(n*l) ∧ OrdinarySource D f ∧
      StoredMatrix (D.X₀*(D.Q*D.F)) 193003 f ∧ StoredMatrix (D.Sᴴ*D.W₀) 193004 f ∧
      (∀ z, z < a.indices 31 → f.memory z=a.memory z) ∧
      (∀ i, 1730 ≤ i → i∉[193003,193004,193033,193034] → f.indices i=a.indices i) ∧
      ∀ i, 9 ≤ i → f.registers i=a.registers i := by
  obtain ⟨u,b,ex,hb,cost,ptr,top,prod,mem,ix,re⟩:=actual_left sch hq a pc
  have nn:=data.dim;have ll:=data.leftRank
  simp only [nn,ll] at cost top
  have grow:a.indices 31≤b.indices 31:=by omega
  let c:MachineState:={b with pc:=0}
  have keep:∀ i∈[180000,181210,181211,120001,120002,120003,181212,187173,181213],c.indices i=a.indices i:=by
    intro i h;apply ix i <;> simp_all only [List.mem_cons,List.not_mem_nil,or_false] <;> omega
  have mid:OrdinarySource D c:=data.transfer keep grow mem
  have left:StoredMatrix (D.X₀*(D.Q*D.F)) 193003 c:=by
    refine ⟨?_,?_⟩
    · change b.indices 193003+2*n*l≤b.indices 31
      rw [ptr,top,Nat.mul_assoc]
    · change rawMatrix b.memory (b.indices 193003) n l=_
      rw [ptr,←data.x.words,←qf.words]
      rw [←nn,←ll];exact prod
  have adj:StoredMatrix D.Sᴴ 184103 c:=stored_matrix_transfer sh (ix _ (by decide) (by decide)) grow mem
  obtain ⟨v,f,go,hf,time,out,front,prodR,old,idx,reg⟩:=actual_right sch hq c rfl
  have cn:=mid.dim;have cl:=mid.leftRank
  simp only [cn,cl] at time front
  have growing:c.indices 31≤f.indices 31:=by omega
  have kept:∀ i∈[180000,181210,181211,120001,120002,120003,181212,187173,181213],f.indices i=c.indices i:=by
    intro i h;apply idx i <;> simp_all only [List.mem_cons,List.not_mem_nil,or_false] <;> omega
  have finalData:=mid.transfer kept growing old
  have finalL:=stored_matrix_transfer left (idx _ (by decide) (by decide)) growing old
  have finalR:StoredMatrix (D.Sᴴ*D.W₀) 193004 f:=by
    refine ⟨?_,?_⟩
    · rw [out,front,Nat.mul_assoc,Nat.mul_comm l n]
    · rw [out,←adj.words,←mid.w.words]
      rw [←cn,←cl];exact prodR
  let final:=relocateState (actualLeft sch).length f
  have both:=execute_sequence _ _ _ _ _ _ _ ex hb go
  refine ⟨_,final,both,halted_sequence _ _ _ hf,by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · change f.indices 31=a.indices 31+4*(n*l);change f.indices 31=b.indices 31+2*(n*l) at front;omega
  · change OrdinarySource D (relocateState (actualLeft sch).length f)
    exact finalData.transfer (fun i _=>rfl) le_rfl (fun z _=>rfl)
  · exact stored_matrix_transfer finalL rfl le_rfl (fun z _=>rfl)
  · exact stored_matrix_transfer finalR rfl le_rfl (fun z _=>rfl)
  · intro z hz;exact (old z (hz.trans_le grow)).trans (mem z hz)
  · intro i hi skip;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at skip
    exact (idx i hi (by simp;tauto)).trans (ix i (by omega) (by simp;tauto))
  · intro i hi;exact (reg i hi).trans (re i hi)
end NLARootBatch.ActualTrial
end
