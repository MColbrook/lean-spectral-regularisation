module

public import SpectralRegularisation.Implementation.RootBatchActualMomentCountToMarkedTargetsWork
public import SpectralRegularisation.Implementation.RootBatchCofactorPortsAfterCountWork
public import SpectralRegularisation.Implementation.RootBatchMarkedSourceToLaneInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace NLARootBatch.Gather
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLAResolventVectorAccuracy NLARootGeneralCandidate
 NLASpectralBounds NLABalancedRecoveryStageSequence NLARootBatch.Packed NLAResolventVectorAlgebra NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator
structure AbsoluteAdjugateSources {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (pick:Selected D z) (a:MachineState):Prop where
  rightWidth:a.indices 181210=r
  leftWidth:a.indices 181211=s
  rawR:a.indices 113711+2*(r*n)≤a.indices 31
  rawL:a.indices 113712+2*(n*s)≤a.indices 31
  R:∀ k i,rawMatrix a.memory (a.indices 113711) r n k i=(rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate k (pick.rc i)
  L:∀ i k,rawMatrix a.memory (a.indices 113712) n s i k=(leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (pick.lr i) k
theorem strict_count_to_cofactor_sources {n r s m:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z}
    (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (inj:Function.Injective z) (a:MachineState) (pc:a.pc=0)
    (source:RealMomentSource D z pick m a) (raw:AbsoluteAdjugateSources D z pick a):
    let M:=(2:ℝ)^20*(n:ℝ)/a.registers 106180
    ∃ t f score,execute countedWithTargetNorms t a=some f ∧ Halted countedWithTargetNorms f ∧ TargetCountWords D z pick m a f score ∧
      (f.indices 107700≤f.indices 114013 → ∃ (u:ℕ) (b:MachineState) (ids:Fin (a.indices 107700)→Fin n),
        execute momentCountAndLabels (t+1+u) a=some b ∧ Halted momentCountAndLabels b ∧
        t+1+u≤2000*(n+1)*(m+1)^2+32*n+5017*(n+1)*(Nat.clog 2 (n+1)+1)+57*a.indices 107700+78 ∧
        MarkedCofactorSources D z pick ids b ∧ Function.Injective ids ∧
        (∀ j,4*M<score (ids j) ∧ NLAPolynomialDegree.readComplex b.memory (b.indices 130858) j.val=z (ids j)) ∧
        b.indices 130858+2*a.indices 107700≤b.indices 31 ∧
        a.indices 31≤b.indices 31 ∧ b.indices 91010=a.indices 91010 ∧ ∀ x,x<a.indices 31 → b.memory x=a.memory x):=by
  intro M
  obtain ⟨t,f,score,go,hf,time,count⟩:=execute_count_and_retain_target_norms near inj a pc source
  refine ⟨t,f,score,go,hf,count,?_⟩
  intro enough
  let c:={f with pc:=0}
  have pos (i:Fin n):0≤score i:=by
    have gp:=(nearestGap_positive_attained_minimum D.μ (current_roots_injective D) i (fin_has_other_index D.dimension i)).1
    exact (div_nonneg (div_nonneg (norm_nonneg _) gp.le) (by norm_num)).trans (count.scores i).2.1
  obtain ⟨u,b,ids,ex,hb,bill,inject,labels,nodes,front,read,old⟩:=strict_labels_from_counted_words source count.reset rfl enough pos
  have idx:=original_source_after_label_selection ex
  have kept:=counted_cofactor_source_ports go
  have ix (k:ℕ) (hk:k∈[91010,113711,113712,181210,181211]):b.indices k=a.indices k:=by
    apply Eq.trans _ (kept _ hk);apply idx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk ⊢;omega
  have af:a.indices 31≤f.indices 31:=by rw [count.front];omega
  have fb:f.indices 31≤b.indices 31:=by change b.indices 31=f.indices 31+2*n+4*a.indices 107700 at front;omega
  have earlier (x:ℕ) (hx:x<a.indices 31):b.memory x=a.memory x:=(old x (hx.trans_le af)).trans (count.frame x hx)
  have normR:b.indices 184207=a.indices 31:=(idx _ (by decide)).trans count.right
  have normL:b.indices 184208=a.indices 31+2*n+4*m+2:=(idx _ (by decide)).trans count.left
  have intact:MarkedCofactorSources D z pick ids b:=by
    refine ⟨(idx _ (by decide)).trans count.size,(idx _ (by decide)).trans count.cap,
      (ix _ (by decide)).trans raw.rightWidth,(ix _ (by decide)).trans raw.leftWidth,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [ix _ (by decide)];exact (raw.rawR.trans af).trans fb
    · rw [ix _ (by decide)];exact (raw.rawL.trans af).trans fb
    · intro k i;rw [ix 113711 (by decide)];exact (matrix_entry_frame raw.rawR earlier k i).trans (raw.R k i)
    · intro i k;rw [ix 113712 (by decide)];exact (matrix_entry_frame raw.rawL earlier i k).trans (raw.L i k)
    · intro side;apply le_trans _ fb
      cases side
      · change b.indices 184207+2*n≤f.indices 31;rw [normR,count.front];omega
      · change b.indices 184208+2*n≤f.indices 31;rw [normL,count.front];omega
    · intro side i
      obtain ⟨right,left⟩:=count.normWords i
      have il:=i.isLt
      cases side
      · change squaredNormEstimate (b.memory (b.indices 184207+2*i.val)) _
        rw [normR,old _ (by change _<f.indices 31;rw [count.front];omega),←count.right,right];exact source.right i
      · change squaredNormEstimate (b.memory (b.indices 184208+2*i.val)) _
        rw [normL,old _ (by change _<f.indices 31;rw [count.front];omega),←count.left,left];exact source.left i
    · rw [labels,front];omega
    · intro j;exact congrArg Complex.re (read j).2.1
  have final:=execute_sequence _ _ _ _ _ _ _ go hf ex
  let out:=relocateState countedWithTargetNorms.length b
  have carried:MarkedCofactorSources D z pick ids out:=⟨intact.dimension,intact.count,intact.rightWidth,intact.leftWidth,intact.rawR,intact.rawL,intact.R,intact.L,intact.normLive,intact.measured,intact.labelsLive,intact.labels⟩
  refine ⟨u,out,ids,final,halted_sequence _ _ _ hb,by omega,carried,inject,fun j=>⟨(read j).1,(read j).2.2⟩,?_,af.trans fb,ix _ (by decide),earlier⟩
  change b.indices 130858+2*a.indices 107700≤b.indices 31
  rw [nodes,front];omega
end NLARootBatch.Gather
end
