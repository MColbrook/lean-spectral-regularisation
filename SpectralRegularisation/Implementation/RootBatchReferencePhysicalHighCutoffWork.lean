module

public import SpectralRegularisation.Implementation.RootBatchReferenceHighSizeScanWork
public import SpectralRegularisation.Implementation.RootBatchReferenceHighPrecisionSuffixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode
  NLARootBatch.OccupiedGroups NLARootBatch.PrecisionGroups NLARootBatch.ReferenceTransport NLANaturalDecoder
open scoped BigOperators

def copyHighSize:Program:=[.copy 0 185150 1,.halt]
def highCopied (s:MachineState):MachineState:={s with pc:=1,registers:=Function.update s.registers 0 (s.registers 185150)}
theorem copy_high_size (s:MachineState) (pc:s.pc=0):
    execute copyHighSize 1 s=some (highCopied s) ∧ Halted copyHighSize (highCopied s):=by
  constructor
  · simp [execute,step,pc,copyHighSize,highCopied]
  · rfl

def decodeHighSize:=sequenceProgram (sequenceProgram copyHighSize decoderProgram) (program (saveGroupField 185150))

theorem decode_high_size (a:MachineState) (pc:a.pc=0) (d:ℕ) (word:a.registers 185150=(d:ℝ)):
    ∃ t f,execute decodeHighSize t a=some f ∧ Halted decodeHighSize f ∧ t≤14+11*Nat.clog 2 (d+1) ∧
      f.indices 185150=d ∧ f.memory=a.memory ∧
      (∀ k,5≤k → k≠181223 → k≠185150 → f.indices k=a.indices k) ∧
      ∀ k,4≤k → f.registers k=a.registers k:=by
  obtain ⟨cp,hc⟩:=copy_high_size a pc
  let b:={highCopied a with pc:=0}
  have w:b.registers 0=(d:ℝ):=by simpa [b,highCopied] using word
  obtain ⟨u,h,run,stop,_,cost,valh,_,_,_,mem,ix,rx⟩:=decoderProgram_correct d b rfl w
  let s:={relocateState copyHighSize.length h with pc:=0}
  obtain ⟨save,hs,fr⟩:=program_correct (saveGroupField 185150) s rfl
  have pre:=execute_sequence _ _ _ _ _ _ _ cp hc run
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre (halted_sequence _ _ _ stop) save,halted_sequence _ _ _ hs,?_,?_,?_,?_,?_⟩
  · change 1+1+u+1+2≤_;omega
  · change (NLANaturalIndexCode.run (saveGroupField 185150) s).indices 185150=d
    simpa [relocateState,b,highCopied,saveGroupField,NLANaturalIndexCode.run,applyAssignment,destination,value,s] using valh
  · exact (run_memory (saveGroupField 185150) s).trans mem
  · intro k big notTmp notDst
    change (NLANaturalIndexCode.run (saveGroupField 185150) s).indices k=_
    simpa [relocateState,b,highCopied,saveGroupField,NLANaturalIndexCode.run,applyAssignment,destination,value,s,Function.update_apply,notTmp,notDst] using ix k big
  · intro k big
    change (NLANaturalIndexCode.run (saveGroupField 185150) s).registers k=_
    rw [run_reals];change h.registers k=_;rw [rx k big]
    simp [b,highCopied,Function.update_apply,show k≠0 by omega]

def highPrecisionScan:=sequenceProgram highRealScan decodeHighSize

/-- The sorted five-word directory suffices.  The individual bits are compared
with the literal cutoff supplied in index register 185151.  Register 185150
receives the source-rank cutoff in the same memory as the stored reference. -/
theorem scan_high_precision_directory {n:ℕ} (level:Fin n→ℕ) (τ:ℕ) (a:MachineState) (pc:a.pc=0)
    (desc:Antitone level) (count:a.indices 180012=groupCount level) (cut:a.indices 185151=τ)
    (rows:∀ g,StoredRun level (a.indices 180013) g a.memory):
    ∃ t f,execute highPrecisionScan t a=some f ∧ Halted highPrecisionScan f ∧
      t≤13*groupCount level+21+11*Nat.clog 2 (highCount level τ+1) ∧
      f.indices 185150=highCount level τ ∧ f.indices 185151=τ ∧ f.memory=a.memory ∧
      (∀ i:Fin n,i.val<f.indices 185150 ↔ τ<2^(level i)) ∧
      f.indices 185150*τ≤∑ i:Fin n,2^(level i) ∧ f.indices 185150≤n ∧
      (∀ k,5≤k → k∉highIndexChanges → k≠181223 → k≠185150 → f.indices k=a.indices k) ∧
      ∀ k,4≤k → (k<185150 ∨ 185153<k) → f.registers k=a.registers k:=by
  classical
  let bits:=fun g=>2^(groupLevel level g)
  let w:=groupSize level
  have counts:highPartial w bits τ (groupCount level)=highCount level τ:=by
    rw [←high_group_count level τ]
    unfold highPartial
    rw [←Fin.sum_univ_eq_sum_range (highContribution w bits τ) (groupCount level)]
    apply Finset.sum_congr rfl;intro g _
    simp [highContribution,highGroupSize,w,bits]
  obtain ⟨u,s,run,stop,price,num,mem,ix,rx⟩:=scan_high_sizes w bits τ a pc count cut
    (fun g=>⟨(rows g).2.1,(rows g).2.2.1⟩)
  let c:={s with pc:=0}
  rw [counts] at num
  obtain ⟨v,f,ex,halt,charge,out,mem2,ix2,rx2⟩:=decode_high_size c rfl (highCount level τ) num
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ run stop ex,halted_sequence _ _ _ halt,?_,out,?_,mem2.trans mem,?_,?_,?_,?_,?_⟩
  · omega
  · exact (ix2 _ (by decide) (by decide) (by decide)).trans ((ix _ (by decide)).trans cut)
  · intro i;change i.val<f.indices 185150 ↔ _;rw [out];exact high_labels_are_prefix level τ desc i
  · change f.indices 185150*τ≤_;rw [out];exact high_bit_mass level τ
  · change f.indices 185150≤_;rw [out];exact high_count_le level τ
  · intro k big ok no1 no2;exact (ix2 k big no1 no2).trans (ix k ok)
  · intro k big outside;exact (rx2 k big).trans (rx k outside)
end NLARootBatch.MomentGeometry
end
