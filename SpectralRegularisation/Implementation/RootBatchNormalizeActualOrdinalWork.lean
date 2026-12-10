module

public import SpectralRegularisation.Implementation.RootBatchTargetLaneInputsWork
public import SpectralRegularisation.Implementation.RootBatchGatherRoutedOriginalTargetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAResolventTrueVectors NLARootGeneralCandidate
open scoped Matrix.Norms.L2Operator
def normalizedOrdinal (side:Bool):=sequenceProgram decodeTargetLabel (routedAndSavedTarget side)
theorem normalize_actual_ordinal {n r s m h B:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} {ids:Fin m→Fin n}
    (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (H:D.H≤(2:ℝ)^h) (side:Bool) (j:Fin m) (a:MachineState) (pc:a.pc=0)
    (ord:a.indices 143010=j.val) (source:TargetLaneInputs D z pick ids side h B a):
    let i:=ids j
    let w:=if side then s else r
    let dst:=panelRowAddress a side w
    let V:=actualTargetNorm D (z i) (pick.rc i) (pick.lr i) side
    let N:=actualTargetNorm D (D.μ i) (pick.rc i) (pick.lr i) side
    ∃ t f P,execute (normalizedOrdinal side) t a=some f ∧ Halted (normalizedOrdinal side) f ∧
      t≤11*Nat.clog 2 (n+1)+56*(Nat.clog 2 (h*(8*n)+8)+1)+95*w+176 ∧
      f.memory (scaleWordAddress a side)=P ∧ isBinaryScale P ∧ 0<P ∧ V/P≤2 ∧ P≤4*N ∧
      (∀ k<w,NLAPolynomialDegree.readComplex f.memory dst k=orientedAdjugateWord side D (z i) (pick.rc i) (pick.lr i) k/(P:ℂ)) ∧
      (∀ x,x<a.indices 125 → (x<dst ∨ dst+2*w≤x) → x≠scaleWordAddress a side → f.memory x=a.memory x) ∧
      ∀ k,k∈targetProtectedPorts → k≠184200 → f.indices k=a.indices k:=by
  intro i w dst V N
  have raw:a.memory (targetLabelAddress a)=(i.val:ℝ):=by unfold targetLabelAddress;rw [ord];exact source.labels j
  obtain ⟨u,b,ex,hb,bt,label,mem,ix,_⟩:=read_actual_target_ordinal a pc i.val raw
  let c:={b with pc:=0}
  have frame (k:ℕ) (hk:k∈targetProtectedPorts) (avoid:k≠184200):c.indices k=a.indices k:=by
    apply ix <;> simp only [targetProtectedPorts,List.mem_cons,List.not_mem_nil,or_false] at hk <;> omega
  have src:TargetLaneInputs D z pick ids side h B c:=source.transport (fun k hk _ non=>frame k hk non) (fun x _=>congrFun mem x)
  have ordinal:c.indices 143010=j.val:=(frame _ (by decide) (by decide)).trans ord
  have inside:c.indices 143010<m:=ordinal.symm ▸ j.isLt
  obtain ⟨lower,row,scale,room⟩:=target_lane_intervals src.layout inside
  have before:c.indices (normBasePort side)+2*i.val<panelRowAddress c side w:=by
    have bound:=src.normLive;have il:=i.isLt;exact lt_of_lt_of_le (by omega) lower
  have measured:=src.measured i
  obtain ⟨v,f,P,go,hf,cost,saved,bin,pos,norm,maxP,words,old,ports⟩:=gather_routed_original_target
    D z pick i (near _) h H side c rfl src.dimension label src.rightWidth src.leftWidth src.exponent B src.rawR src.rawL src.layout.guard
    (fun k=>src.R k i) (fun k=>src.L i k) before row scale room measured.1 measured.2
  have ptr:panelRowAddress c side w=dst:=by
    unfold dst panelRowAddress
    rw [frame _ (by cases side <;> decide) (by cases side <;> decide),frame 143010 (by decide) (by decide)]
  have scaleEq:scaleWordAddress c side=scaleWordAddress a side:=by
    unfold scaleWordAddress;rw [frame _ (by cases side <;> decide) (by cases side <;> decide),frame 143010 (by decide) (by decide)]
  have cap:c.indices 125=a.indices 125:=frame _ (by decide) (by decide)
  have logLe:=Nat.clog_mono_right 2 (show i.val+1≤n+1 by have il:=i.isLt;omega)
  rw [ptr] at words old
  rw [scaleEq] at saved old
  rw [cap] at old
  refine ⟨_,_,P,execute_sequence _ _ _ _ _ _ _ ex hb go,halted_sequence _ _ _ hf,by omega,saved,bin,pos,norm,maxP,words,?_,?_⟩
  · intro x hx outside ne;exact (old x hx outside ne).trans (congrFun mem x)
  · intro k hk avoid;exact (ports k hk).trans (frame k hk avoid)
end NLARootBatch.Packed
end
