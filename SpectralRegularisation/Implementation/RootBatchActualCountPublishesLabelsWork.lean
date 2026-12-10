module

public import SpectralRegularisation.Implementation.RootBatchCountOriginalNormWordsWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalOriginalTargetLabelsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Gather
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAResolventTrueVectors NLARootGeneralCandidate
open scoped Matrix.Norms.L2Operator
def labelsFromActualCount:=sequenceProgram (program resetCountNodes) originalMarkedLabelArray
theorem strict_labels_from_counted_words {n r s m:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z}
    {a f:MachineState} {score:Fin n→ℝ} (source:RealMomentSource D z pick m a) (count:TargetCountWords D z pick m a f score)
    (pc:f.pc=0) (enough:f.indices 107700≤f.indices 114013) (nonneg:∀ i,0≤score i):
    let M:=(2:ℝ)^20*(n:ℝ)/a.registers 106180
    ∃ (t:ℕ) (b:MachineState) (ids:Fin (a.indices 107700)→Fin n),execute labelsFromActualCount t f=some b ∧ Halted labelsFromActualCount b ∧
      t≤17*n+57*a.indices 107700+35 ∧ Function.Injective ids ∧
      b.indices 130857=f.indices 31+2*n ∧ b.indices 130858=f.indices 31+2*n+2*a.indices 107700 ∧
      b.indices 31=f.indices 31+2*n+4*a.indices 107700 ∧
      (∀ i,4*M<score (ids i) ∧ NLAPolynomialDegree.readComplex b.memory (b.indices 130857) i.val=((ids i).val:ℝ) ∧
        NLAPolynomialDegree.readComplex b.memory (b.indices 130858) i.val=z (ids i)) ∧
      ∀ x,x<f.indices 31 → b.memory x=f.memory x:=by
  intro M
  let c:={run resetCountNodes f with pc:=0}
  obtain ⟨prep,hp,_⟩:=program_correct resetCountNodes f pc
  have mem:c.memory=f.memory:=run_memory _ _
  have ix (k:ℕ) (a0:k≠114001) (a1:k≠184240):c.indices k=f.indices k:=by
    simp [c,resetCountNodes,run,applyAssignment,value,destination,Function.update_of_ne a0,Function.update_of_ne a1]
  have ptr:c.indices 114001=a.indices 113707:=by simp [c,resetCountNodes,run,applyAssignment,value,destination,count.oldNodes]
  have top:c.indices 31=f.indices 31:=ix _ (by decide) (by decide)
  have scores:c.indices 114011=f.indices 114011:=ix _ (by decide) (by decide)
  have allow:c.indices 107700=a.indices 107700:=(ix _ (by decide) (by decide)).trans count.cap
  have previous:a.indices 31≤f.indices 31:=by rw [count.front];omega
  have nodesLive:c.indices 114001+2*n≤c.indices 31:=by rw [ptr,top];exact source.nodes.trans previous
  have read (i:Fin n):NLAPolynomialDegree.readComplex c.memory (c.indices 114001) i.val=z i:=by
    rw [mem,ptr];apply Eq.trans _ (source.read i);apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ count.frame
    have h:=source.nodes;have il:=i.isLt;omega
  have marked:c.indices 107700≤(markedLabels score M).length:=by rw [←count.count,ix _ (by decide) (by decide)];exact enough
  have nonnegM:0≤M:=by unfold M;have rad:=source.rad;positivity
  have real:c.registers 114001=4*M:=(congrFun (run_reals resetCountNodes f) _).trans count.threshold
  obtain ⟨u,b,ids,go,hb,cost,injection,labels,nodes,front,readout,old⟩:=physical_marked_labels_and_nodes n z score M c rfl
    ((ix _ (by decide) (by decide)).trans count.size) nodesLive (by rw [top,scores,count.scoreLive]) real nonnegM nonneg
    (fun i=>by rw [mem,scores];exact (count.scores i).1) marked read
  let id':Fin (a.indices 107700)→Fin n:=fun j=>ids (Fin.cast allow.symm j)
  have inject:Function.Injective id':=fun i j e=>Fin.ext (congrArg (fun x:Fin (c.indices 107700)=>x.val) (injection e))
  rw [allow,top] at nodes front
  rw [top] at labels
  rw [allow] at cost
  refine ⟨_,_,id',execute_sequence _ _ _ _ _ _ _ prep hp go,halted_sequence _ _ _ hb,?_,inject,labels,nodes,front,fun i=>readout (Fin.cast allow.symm i),?_⟩
  · change 2+1+u≤_;omega
  · intro x hx;exact (old x (top.symm ▸ hx)).trans (congrFun mem x)
end NLARootBatch.Gather
end
