module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetZeroMomentSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentEmbed NLARootBatch.Gather NLARootGeneralCandidate NLAResolventTrueVectors NLAResolventVectorAccuracy NLALocalIterationMixedMomentExecutionData NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator
theorem zero_rank_moments_with_space {n r l:ℕ}(D:SourceData n r l)(z:Fin n→ℂ)(pick:Selected D z)
    (a:MachineState)(pc:a.pc=0)(dim:a.indices 180000=n)(right:a.indices 187430=0)(left:a.indices 187440=0)
    (head:∀side,a.indices (headPort side)+n≤a.indices 31)(radius:0<a.registers 106180)
    (nodes:a.indices 113707+2*n≤a.indices 31)(pair:a.indices 140017+2*n≤a.indices 31)
    (zn:∀i:Fin n,memWord a.memory (a.indices 113707) i.val=z i)
    (pi:∀i:Fin n,memWord a.memory (a.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i))
    (rh:∀i:Fin n,squaredNormEstimate (a.memory (a.indices (headPort false)+i.val)) ‖sourceRight D (z i) (pick.rc i)‖)
    (lh:∀i:Fin n,squaredNormEstimate (a.memory (a.indices (headPort true)+i.val)) ‖sourceLeft D (z i) (pick.lr i)‖):
    ∃t f,execute zeroRankMoments t a=some f ∧ Halted zeroRankMoments f ∧
      t≤32*n+2*configuredPrice n 1+85 ∧ RealMomentSource D z pick 2 f ∧ f.indices 31=expandedEnd (expandedEnd (a.indices 31+8*n) n 1) n 1 ∧
      (∀x,x<a.indices 31 → f.memory x=a.memory x):=by
  obtain ⟨u,b,run,hb,fee,width,ord,top,values,spans,keep,ix,re⟩:=rank_zero_physical_heads a pc right left
  rw [dim] at fee ord top values spans
  let c:MachineState:={b with pc:=0}
  have Z:c.indices 113707=a.indices 113707:=ix _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have P:c.indices 140017=a.indices 140017:=ix _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have grow:a.indices 31≤c.indices 31:=by change a.indices 31≤b.indices 31;rw [top];omega
  have pre:∀x,x<a.indices 31 → c.memory x=a.memory x:=keep
  have R:∀i:Fin n,squaredNormEstimate (headAndTail false 1 i.val c) ‖sourceRight D (z i) (pick.rc i)‖:=by
    intro i;change squaredNormEstimate (headAndTail false 1 i.val b) _;rw [values false (head _) i];exact rh i
  have L:∀i:Fin n,squaredNormEstimate (headAndTail true 1 i.val c) ‖sourceLeft D (z i) (pick.lr i)‖:=by
    intro i;change squaredNormEstimate (headAndTail true 1 i.val b) _;rw [values true (head _) i];exact lh i
  obtain ⟨v,f,op,hf,time,realSource,top2,mem,_,_⟩:=embed_real_moments D z pick c rfl ord width
    (by change 0<b.registers 106180;rw [re _ (by decide)];exact radius)
    (by obtain ⟨a0,a1,a2⟩:=spans false (head _);exact ⟨a0,a1,a2⟩) (by obtain ⟨a0,a1,a2⟩:=spans true (head _);exact ⟨a0,a1,a2⟩) (by rw [Z];exact nodes.trans grow)
    (by rw [P];exact pair.trans grow)
    (fun i=>by rw [Z];exact (NLARootBatch.MomentEmbed.read_before pre (by have:=i.isLt;omega)).trans (zn i))
    (fun i=>by rw [P];exact (NLARootBatch.MomentEmbed.read_before pre (by have:=i.isLt;omega)).trans (pi i)) R L
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ run hb op,halted_sequence _ _ _ hf,
    by change u+1+v≤_;omega,by rcases realSource with ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13⟩;exact ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13⟩,by change f.indices 31=_;rw [top2];change expandedEnd (expandedEnd (b.indices 31) n 1) n 1=_;rw [top],fun x small=>(mem x (small.trans_le grow)).trans (keep x small)⟩
end NLARootBatch.LocalTarget
end
