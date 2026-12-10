module

public import SpectralRegularisation.Implementation.RootBatchActualCountPublishesLabelsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.Gather
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLAResolventVectorAccuracy NLARootGeneralCandidate
 NLASpectralBounds NLABalancedRecoveryStageSequence NLAPolynomialProjectorBounds
open scoped Matrix.Norms.L2Operator
def momentCountAndLabels:=sequenceProgram countedWithTargetNorms labelsFromActualCount
theorem TargetCountWords.reset {n r s m:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} {a f:MachineState} {score:Fin n→ℝ}
    (h:TargetCountWords D z pick m a f score):TargetCountWords D z pick m a {f with pc:=0} score:=
  ⟨h.size,h.oldNodes,h.right,h.left,h.front,h.count,h.cap,h.scoreLive,h.threshold,h.frame,h.normWords,h.scores⟩
theorem actual_count_to_selected_targets {n r s m:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z}
    (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (inj:Function.Injective z) (a:MachineState) (pc:a.pc=0) (source:RealMomentSource D z pick m a):
    let M:=(2:ℝ)^20*(n:ℝ)/a.registers 106180
    ∃ t f score,execute countedWithTargetNorms t a=some f ∧ Halted countedWithTargetNorms f ∧ TargetCountWords D z pick m a f score ∧
      (f.indices 107700≤f.indices 114013 → ∃ (u:ℕ) (b:MachineState) (ids:Fin (a.indices 107700)→Fin n),
        execute momentCountAndLabels (t+1+u) a=some b ∧ Halted momentCountAndLabels b ∧
        t+1+u≤2000*(n+1)*(m+1)^2+32*n+5017*(n+1)*(Nat.clog 2 (n+1)+1)+57*a.indices 107700+78 ∧ Function.Injective ids ∧
        (∀ i,4*M<score (ids i) ∧ NLAPolynomialDegree.readComplex b.memory (b.indices 130857) i.val=((ids i).val:ℝ) ∧
          NLAPolynomialDegree.readComplex b.memory (b.indices 130858) i.val=z (ids i)) ∧
        (∀ i:Fin n,b.memory (a.indices 31+2*i.val)=targetRawNorm a m false i.val ∧
          b.memory (a.indices 31+2*n+4*m+2+2*i.val)=targetRawNorm a m true i.val) ∧
        (∀ x,x<a.indices 31 → b.memory x=a.memory x) ∧ b.indices 31=f.indices 31+2*n+4*a.indices 107700):=by
  intro M
  obtain ⟨t,f,score,go,hf,time,count⟩:=execute_count_and_retain_target_norms near inj a pc source
  refine ⟨t,f,score,go,hf,count,?_⟩
  intro enough
  let c:={f with pc:=0}
  have pos (i:Fin n):0≤score i:=by
    have gp:=(nearestGap_positive_attained_minimum D.μ (current_roots_injective D) i (fin_has_other_index D.dimension i)).1
    have h:0≤trueRatio D i:=div_nonneg (norm_nonneg _) gp.le
    exact (div_nonneg h (by norm_num)).trans (count.scores i).2.1
  obtain ⟨u,b,ids,ex,hb,bill,inject,_,_,front,read,old⟩:=strict_labels_from_counted_words source count.reset rfl enough pos
  refine ⟨u,_,ids,execute_sequence _ _ _ _ _ _ _ go hf ex,halted_sequence _ _ _ hb,by omega,inject,read,?_,?_,front⟩
  · intro i
    obtain ⟨rr,ll⟩:=count.normWords i
    rw [count.right] at rr
    rw [count.left] at ll
    have lt:=i.isLt
    have tR:a.indices 31+2*i.val<f.indices 31:=by rw [count.front];omega
    have tL:a.indices 31+2*n+4*m+2+2*i.val<f.indices 31:=by rw [count.front];omega
    exact ⟨(old _ tR).trans rr,(old _ tL).trans ll⟩
  · intro x hx
    have top:a.indices 31≤f.indices 31:=by rw [count.front];omega
    exact (old x (hx.trans_le top)).trans (count.frame x hx)
end NLARootBatch.Gather
end
