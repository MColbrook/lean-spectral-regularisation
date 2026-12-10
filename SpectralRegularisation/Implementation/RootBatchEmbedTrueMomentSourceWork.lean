module

public import SpectralRegularisation.Implementation.RootBatchWidenPairedMomentTablesWork
public import SpectralRegularisation.Implementation.RootBatchWidenFinalMomentPortsWork
public import SpectralRegularisation.Implementation.RootBatchMomentPhysicalHeadTailIdentityWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 24576
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentExecutionData
  NLARootBatch.Gather NLARootGeneralCandidate NLAResolventTrueVectors NLAResolventVectorAccuracy NLASpectralBounds
open scoped Matrix.Norms.L2Operator
local instance(k:ℕ):Decidable (rowKeeps k):=by unfold rowKeeps;infer_instance
local instance(c k:ℕ):Decidable (sweepRegs c k):=by unfold sweepRegs;infer_instance
local instance(k:ℕ):Decidable (bankKeeps k):=by unfold bankKeeps;infer_instance
local instance(side:Bool)(k:ℕ):Decidable (sideKeeps side k):=by unfold sideKeeps;infer_instance
def embedMoments:=sequenceProgram pairedSides (program momentPorts)
def headAndTail (side:Bool)(m i:ℕ)(a:MachineState):ℝ:=
  a.memory (a.indices (headPort side)+i)+(rowForm m (a.indices (187530+planeOffset side)) (a.indices (187531+planeOffset side)) i a.memory).re
theorem embed_real_moments {n r l m:ℕ}(D:SourceData n r l)(z:Fin n→ℂ)(pick:Selected D z)(a:MachineState)(pc:a.pc=0)
    (size:a.indices 187515=n)(width:a.indices 187500=m)(radius:0<a.registers 106180)
    (R:TailSpans false n m a)(L:TailSpans true n m a)(nodes:a.indices 113707+2*n≤a.indices 31)(pair:a.indices 140017+2*n≤a.indices 31)
    (zn:∀ i:Fin n,memWord a.memory (a.indices 113707) i.val=z i)
    (pi:∀ i:Fin n,memWord a.memory (a.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i))
    (right:∀ i:Fin n,squaredNormEstimate (headAndTail false m i.val a) ‖sourceRight D (z i) (pick.rc i)‖)
    (left:∀ i:Fin n,squaredNormEstimate (headAndTail true m i.val a) ‖sourceLeft D (z i) (pick.lr i)‖):
    ∃t f,execute embedMoments t a=some f ∧ Halted embedMoments f ∧ t≤2*configuredPrice n m+52 ∧
      RealMomentSource D z pick (m+1) f ∧ f.indices 31=expandedEnd (expandedEnd (a.indices 31) n m) n m ∧
      (∀x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀k,sideKeeps true k → sideKeeps false k → k∉momentPorts.map destination → f.indices k=a.indices k) ∧
      ∀k,realKeeps k → f.registers k=a.registers k:=by
  obtain ⟨u,b,go,hh,time,h⟩:=paired_tables n m a pc size width R L
  let c:={b with pc:=0}
  let f:=run momentPorts c
  obtain ⟨ex,done,em,er,dim,w,rC,rG,lC,lG,idx⟩:=moment_ports c rfl
  have mm:f.memory=b.memory:=em
  have ctrl(k:ℕ)(kl:sideKeeps true k)(kr:sideKeeps false k)(skip:k∉momentPorts.map destination):f.indices k=a.indices k:=(idx k skip).trans (h.nat k kl kr)
  have front:f.indices 31=expandedEnd (expandedEnd (a.indices 31) n m) n m:=(idx 31 (by decide)).trans h.front
  have bounded:a.indices 31≤f.indices 31:=by rw [front];unfold expandedEnd expandedGBase;omega
  have pre(x:ℕ)(xl:x<a.indices 31):f.memory x=a.memory x:=(congrFun mm x).trans (h.pre x xl)
  have Z:f.indices 113707=a.indices 113707:=ctrl _ (by decide) (by decide) (by decide)
  have P:f.indices 140017=a.indices 140017:=ctrl _ (by decide) (by decide) (by decide)
  have rr(k:ℕ)(ok:realKeeps k):f.registers k=a.registers k:=(congrFun er k).trans (h.re k ok)
  have F:RealMomentSource D z pick (m+1) f:=by
    refine ⟨dim.trans ((h.nat _ (by decide) (by decide)).trans size),?_,w.trans (congrArg (·+1) ((h.nat _ (by decide) (by decide)).trans width)),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [rr _ (by unfold realKeeps;decide)];exact radius
    · change f.indices 15+_≤_;rw [rC];change b.indices 187536+_≤_;rw [h.rC,front];unfold expandedEnd expandedGBase;omega
    · rw [rG];change b.indices 187537+_≤_;rw [h.rG,front];unfold expandedEnd expandedGBase;omega
    · rw [lC];change b.indices 187538+_≤_;rw [h.lC,front];unfold expandedEnd expandedGBase;omega
    · rw [lG];change b.indices 187539+_≤_;rw [h.lG,front];unfold expandedEnd expandedGBase;omega
    · rw [Z];exact nodes.trans bounded
    · rw [P];exact pair.trans bounded
    · intro i;rw [Z];exact (read_before pre (by have:=i.isLt;omega)).trans (zn i)
    · intro i;rw [P];exact (read_before pre (by have:=i.isLt;omega)).trans (pi i)
    · intro i;change squaredNormEstimate ((rowForm _ (f.indices 15) (f.indices 16) i.val f.memory).re) _
      rw [rC,rG,mm];change squaredNormEstimate ((rowForm _ (b.indices 187536) (b.indices 187537) i.val b.memory).re) _
      rw [physical_head_tail_form h.rt i];exact right i
    · intro i;change squaredNormEstimate ((rowForm _ (f.indices 140015) (f.indices 140016) i.val f.memory).re) _
      rw [lC,lG,mm];change squaredNormEstimate ((rowForm _ (b.indices 187538) (b.indices 187539) i.val b.memory).re) _
      rw [physical_head_tail_form h.lt i];exact left i
  exact ⟨_,_,execute_sequence pairedSides (program momentPorts) _ _ _ _ _ go hh ex,halted_sequence _ _ _ done,
    by change u+1+8≤_;omega,⟨F.dim,F.rad,F.features,F.rc,F.rg,F.lc,F.lg,F.nodes,F.pairing,F.read,F.pair,F.right,F.left⟩,front,pre,ctrl,rr⟩
end NLARootBatch.MomentEmbed
end
