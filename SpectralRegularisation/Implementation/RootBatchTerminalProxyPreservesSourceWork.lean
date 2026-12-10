module

public import SpectralRegularisation.Implementation.RootBatchMaterializeRecordedProxyWork
public import SpectralRegularisation.Implementation.RootBatchFirstTrueHeadComputationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.Log.Nominal
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootBatch.Pairing NLARootBatch.ExactHead
  NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather NLAMatrixMemoryRefinement NLAUniformThinProductRoot
theorem terminal_proxy_with_sources {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {n r l d F G k B:ℕ}{D:SourceData n r l}{z:Fin n→ℂ}{pick:Selected D z}{lv:Fin n→ℕ}{R:Bool→CMatrix n}
    (a:MachineState)(pc:a.pc=0)(dim:a.indices 130800=n)(count:a.indices 130802=k)(bank:a.indices 131202=B)
    (live:recordBase n B (k+1)≤a.indices 31)(prev:a.indices 118000+2*(n*n)≤a.indices 31)
    (call:CallSource D z a)(head:HeadMemory D z pick lv R d F G a):
    ∃ t f,execute (materializeProxy sch) t a=some f ∧ Halted (materializeProxy sch) f ∧
      t≤rootClock q w n k+18*(n*n)+k*(30*n+5)+52 ∧
      f.indices 187736=a.indices 31+4*(n*k)+2*(n*n) ∧ f.indices 31=f.indices 187736+2*(n*n) ∧
      readMatrix f.memory (f.indices 187736) n=proxyMatrix (physicalE n a) (recordBase n B 1) k a.memory ∧
      CallSource D z f ∧ HeadMemory D z pick lv R d F G f ∧
      f.indices 114011=a.indices 114011 ∧ f.indices 114013=a.indices 114013 ∧ f.registers 114001=a.registers 114001 ∧
      a.indices 31≤f.indices 31 ∧ (∀ x,x < a.indices 31 → f.memory x=a.memory x) ∧
      (∀ x,1630≤x → (x < 187700 ∨ 187736 < x) → f.indices x=a.indices x) :=by
  obtain ⟨t,f,ex,hf,cost,pointer,front,data,mem,ix,re⟩:=materialize_recorded_proxy sch hq a pc dim count bank live prev
  have grown:a.indices 31≤f.indices 31:=by omega
  have ckeep(i:ℕ)(h:i∈callSourcePorts):f.indices i=a.indices i:=by
    simp only [callSourcePorts,List.mem_cons,List.not_mem_nil,or_false] at h;apply ix <;> omega
  have hkeep(i:ℕ)(h:i∈sharedHeadPorts):f.indices i=a.indices i:=by
    simp only [sharedHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at h;apply ix <;> omega
  exact ⟨t,f,ex,hf,cost,pointer,front,data,call.move ckeep grown mem,head.move grown mem hkeep,
    ix _ (by decide) (by decide),ix _ (by decide) (by decide),re _ (by decide) (by decide),grown,mem,ix⟩
end NLARootBatch.Log.Nominal
end
