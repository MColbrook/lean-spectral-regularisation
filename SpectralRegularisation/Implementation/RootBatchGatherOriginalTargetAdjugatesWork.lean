module

public import SpectralRegularisation.Implementation.RootBatchGatherRawTargetCofactorWork
public import SpectralRegularisation.Implementation.RootGeneralCandidatePairWork
public import SpectralRegularisation.Implementation.RootBatchOriginalAfterTransformWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootGeneralCandidate
  NLAFFTClientCauchyDenseCanonicalData NLAResolventTrueVectors NLAResolventVectorAlgebra
theorem cofactor_gather_panel {side:Bool} {a f:MachineState} {t:ℕ} (ex:execute (gatherSelectedCofactor side) t a=some f):
    f.indices (selectedPanel side)=a.indices (selectedPanel side):=by
  apply execute_keeps_index _ _ _ _ _ _ ex;cases side <;> unfold programKeepsIndex <;> decide +kernel
theorem copy_right_target_row {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (pick:Selected D z) (i:Fin n)
    (a:MachineState) (pc:a.pc=0) (ord:a.indices 184200=i.val) (dim:a.indices 143000=r) (N:a.indices 177003=n)
    (sep:cofactorGatherOrigin a false+r*(2*cofactorGatherStride a false)≤cofactorGatherDest a false)
    (raw:∀ k:Fin r,rawMatrix a.memory (a.indices 113711) r n k i=(rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate k (pick.rc i)):
    ∃ t f,execute (gatherSelectedCofactor false) t a=some f ∧ Halted (gatherSelectedCofactor false) f ∧ t≤28*r+44 ∧
      (∀ k:Fin r,compactValue f false k.val=(rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate k (pick.rc i)) ∧
      (∀ x,x<cofactorGatherDest a false ∨ cofactorGatherDest a false+2*r≤x → f.memory x=a.memory x):=by
  obtain ⟨t,f,ex,hh,clock,words,mem,ix,_⟩:=copy_actual_selected_cofactor a pc false n r dim N (Nat.zero_lt_of_lt i.isLt) sep
  have dst : compactRowBase f false=cofactorGatherDest a false:=by
    unfold compactRowBase cofactorGatherDest;rw [cofactor_gather_panel ex,ix 143000 (by decide) (by decide) (by decide) (by decide),ix 143010 (by decide) (by decide) (by decide) (by decide)]
  refine ⟨t,f,ex,hh,clock,?_,mem⟩
  intro k;unfold compactValue; rw [dst,words k.val k.isLt,ord];exact raw k
theorem copy_left_target_row {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (pick:Selected D z) (i:Fin n)
    (a:MachineState) (pc:a.pc=0) (ord:a.indices 184200=i.val) (dim:a.indices 143000=s) (N:a.indices 177003=n)
    (sep:cofactorGatherOrigin a true+s*(2*cofactorGatherStride a true)≤cofactorGatherDest a true)
    (raw:∀ k:Fin s,rawMatrix a.memory (a.indices 113712) n s i k=(leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (pick.lr i) k):
    ∃ t f,execute (gatherSelectedCofactor true) t a=some f ∧ Halted (gatherSelectedCofactor true) f ∧ t≤28*s+44 ∧
      (∀ k:Fin s,compactValue f true k.val=(leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (pick.lr i) k) ∧
      (∀ x,x<cofactorGatherDest a true ∨ cofactorGatherDest a true+2*s≤x → f.memory x=a.memory x):=by
  obtain ⟨t,f,ex,hh,clock,words,mem,ix,_⟩:=copy_actual_selected_cofactor a pc true n s dim N (Nat.zero_lt_of_lt i.isLt) sep
  have dst : compactRowBase f true=cofactorGatherDest a true:=by
    unfold compactRowBase cofactorGatherDest;rw [cofactor_gather_panel ex,ix 143000 (by decide) (by decide) (by decide) (by decide),ix 143010 (by decide) (by decide) (by decide) (by decide)]
  refine ⟨t,f,ex,hh,clock,?_,mem⟩
  intro k;unfold compactValue; rw [dst,words k.val k.isLt,ord];exact raw k
end NLARootBatch.Packed
end
