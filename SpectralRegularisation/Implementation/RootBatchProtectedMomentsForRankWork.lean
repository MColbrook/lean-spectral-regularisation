module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetProtectedSourceWork
public import SpectralRegularisation.Implementation.RootBatchRankSourceAndDirectoryGuardWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLARootBatch.Pairing NLARootBatch.ExactHead NLARootGeneralCandidate
  NLAResolventTrueVectors NLARootBatch.Gather NLAResolventVectorAccuracy NLARootBatch.MomentEmbed NLARootBatch.LaneGuard
  NLALocalIterationMixedMomentExecutionData NLARootBatch.LocalTarget

def savedMomentPorts:List ℕ := (sourceAndDirectoryPorts ++ headDataPorts ++ callSourcePorts ++ [140017,187480,187481]).eraseDups
theorem preserve_measured_rank_data {n r l d F G m t : ℕ}{D:SourceData n r l}{z:Fin n→ℂ}{pick:Selected D z}
    {lv:Fin n→ℕ}{R:Bool→CMatrix n}{a f:MachineState}{body:Program}
    (call:CallSource D z a)(head:HeadMemory D z pick lv R d F G a)
    (op:execute body t {a with pc:=0}=some f)(stop:Halted body f)(src:RealMomentSource D z pick m f)
    (grow:a.indices 31≤f.indices 31)(mem:∀u,u<a.indices 31 → f.memory u=a.memory u)
    (pairs:a.indices 140017+2*n≤a.indices 31)
    (pairWords:∀i:Fin n,memWord a.memory (a.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i))
    (radius:0<a.registers 106180):
    ∃b,execute (protect body savedMomentPorts) (t+7*savedMomentPorts.length) {a with pc:=0}=some b ∧ Halted (protect body savedMomentPorts) b ∧
      RealMomentSource D z pick m b ∧ CallSource D z b ∧ HeadMemory D z pick lv R d F G b ∧
      b.indices 31=f.indices 31 ∧ b.memory=f.memory ∧ (∀u,u<a.indices 31 → b.memory u=a.memory u) ∧
      ∀i∈savedMomentPorts,b.indices i=a.indices i ∧ b.registers i=a.registers i:=by
  have sm:∀ i∈savedMomentPorts,i<220000:=by decide +kernel
  have fresh:∀i∈[0,1,15,16,31,140015,140016],i∉savedMomentPorts:=by decide +kernel
  have fixed:∀i∈[113707,140017,106180],i∈savedMomentPorts:=by decide +kernel
  obtain ⟨b,go,hb,srcB,fr,ram,ports⟩:=guard_real_moment_source savedMomentPorts sm fresh fixed op stop src grow mem
    call.queries pairs (fun i=>by exact congrFun call.target i) pairWords radius
  have up:a.indices 31≤b.indices 31:=grow.trans_eq fr.symm
  have old(u:ℕ)(hu:u<a.indices 31):b.memory u=a.memory u:=(congrFun ram u).trans (mem u hu)
  have hc:∀i∈callSourcePorts,i∈savedMomentPorts:=by decide +kernel
  have hh:∀i∈headDataPorts,i∈savedMomentPorts:=by decide +kernel
  exact ⟨b,go,hb,srcB,call.move (fun i hi=>(ports i (hc i hi)).1) up old,
    head.move_data up old (fun i hi=>(ports i (hh i hi)).1),fr,ram,old,ports⟩
end NLARootBatch.ReferenceStarter
end
