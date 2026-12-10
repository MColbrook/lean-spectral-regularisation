module

public import SpectralRegularisation.Implementation.RootBatchTargetMomentSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Gather
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLAResolventVectorAccuracy
  NLASpectralBounds NLABalancedRecoveryStageSequence NLANaturalIndexCode
open scoped Matrix.Norms.L2Operator
def countedWithTargetNorms:=sequenceProgram (program freezeNormPointers) momentCountProgram
structure TargetCountWords {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (pick:Selected D z) (m:ℕ) (a f:MachineState) (score:Fin n→ℝ):Prop where
  size:f.indices 177003=n
  oldNodes:f.indices 184246=a.indices 113707
  right:f.indices 184207=a.indices 31
  left:f.indices 184208=a.indices 31+2*n+4*m+2
  front:f.indices 31=a.indices 31+136*n+8*m+4
  count:f.indices 114013=(markedLabels score ((2:ℝ)^20*(n:ℝ)/a.registers 106180)).length
  cap:f.indices 107700=a.indices 107700
  scoreLive:f.indices 114011+2*n=f.indices 31
  threshold:f.registers 114001=4*((2:ℝ)^20*(n:ℝ)/a.registers 106180)
  frame:∀ x,x<a.indices 31 → f.memory x=a.memory x
  normWords:∀ i:Fin n,f.memory (f.indices 184207+2*i.val)=targetRawNorm a m false i.val ∧
    f.memory (f.indices 184208+2*i.val)=targetRawNorm a m true i.val
  scores:∀ i:Fin n,NLAPolynomialDegree.readComplex f.memory (f.indices 114011) i.val=((score i^2:ℝ):ℂ) ∧ trueRatio D i/4≤score i ∧ score i≤4*trueRatio D i
theorem execute_count_and_retain_target_norms {n r s m:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z}
    (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (inj:Function.Injective z) (a:MachineState) (pc:a.pc=0) (source:RealMomentSource D z pick m a):
    ∃ t f score,execute countedWithTargetNorms t a=some f ∧ Halted countedWithTargetNorms f ∧
      t≤2000*(n+1)*(m+1)^2+15*n+5017*(n+1)*(Nat.clog 2 (n+1)+1)+42 ∧ TargetCountWords D z pick m a f score:=by
  obtain ⟨ex,hh,_⟩:=program_correct freezeNormPointers a pc
  let c:={run freezeNormPointers a with pc:=0}
  obtain ⟨hc,value⟩:=moment_source_after_pointer_save source
  obtain ⟨sz,right,left,nd,mem,reg,ix⟩:=freeze_norm_pointer_values a
  obtain ⟨t,u,v,d,b,f,_,_,go,done,clock,ft,count,old,sl,cap,th,norms,scores⟩:=moment_count_retains_raw_norms D z pick near inj c rfl hc.dim hc.rad m hc.features hc.rc hc.rg hc.lc hc.lg hc.nodes hc.pairing hc.read hc.pair hc.right hc.left
  have saved:=norm_ports_through_count go
  have cf:c.indices 31=a.indices 31:=ix 31 (by decide)
  have ca:c.indices 107700=a.indices 107700:=ix 107700 (by decide)
  have cr:c.registers 106180=a.registers 106180:=congrFun reg _
  have dim:f.indices 177003=n:=(saved _ (by decide)).trans (sz.trans source.dim)
  have pR:f.indices 184207=a.indices 31:=(saved _ (by decide)).trans right
  have pL:f.indices 184208=a.indices 31+2*n+4*m+2:=by
    have eq: c.indices 184208=a.indices 31+2*a.indices 0+4*a.indices 1+2:=left
    rw [saved _ (by decide),eq,source.dim,source.features]
  let score:=estimatedRatio D z pick (fun i=>targetRawNorm c m false i.val) (fun i=>targetRawNorm c m true i.val) b
  change f.indices 114013=(markedLabels score _).length at count
  change ∀ i:Fin n, _ ∧ trueRatio D i/4≤score i ∧ score i≤4*trueRatio D i at scores
  rw [cr] at th count
  refine ⟨_,_,score,execute_sequence _ _ _ _ _ _ _ ex hh go,halted_sequence _ _ _ done,?_,?_⟩
  · change 11+1+(t+1+(u+1+v))≤_;omega
  · refine ⟨dim,(saved _ (by decide)).trans nd,pR,pL,?_,count,cap.trans ca,sl,th,?_,?_,scores⟩
    · change f.indices 31=_;rw [ft,cf]
    · intro x hx;exact (old x (cf.symm ▸ hx)).trans (congrFun mem x)
    · intro i;obtain ⟨U,V⟩:=norms i
      change f.memory (c.indices 31+2*i.val)=targetRawNorm c m false i.val at U
      change f.memory (c.indices 31+2*n+4*m+2+2*i.val)=targetRawNorm c m true i.val at V
      rw [cf] at U V
      change f.memory (f.indices 184207+2*i.val)=_ ∧ f.memory (f.indices 184208+2*i.val)=_
      rw [pR,pL];exact ⟨U.trans (value false _),V.trans (value true _)⟩
end NLARootBatch.Gather
end
