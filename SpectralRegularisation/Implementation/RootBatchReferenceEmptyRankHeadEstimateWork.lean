module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedHeadTailEstimateWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedLowBudgetWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentTriangularColumnNormWork
public import SpectralRegularisation.Implementation.RootAssemblyQRObservedTriangularBoundsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Packed
  NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision NLARootBatch.PrecisionGroups NLARootMixedQR
  NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLARootBatch.ExactHead
  NLARootBatch.MomentConstruction NLAResolventVectorAccuracy NLARootBatch.MomentEmbed
  NLALocalIterationMixedMomentContraction NLALocalIterationMixedMomentExecutionData NLARootBatch.Gather NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator BigOperators
theorem empty_rank_selected_head {p:Parameters}{r l d j:ℕ}{A base:CMatrix p.n}
    {a ready chosen origin:MachineState}(obs:RoundObservation p A base j a ready chosen)(flag:chosen.indices 114016=2)
    (D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(X:D.X₀=physicalX p.n a)(W:D.W₀=physicalW p.n a)
    (side:Bool)(Q:CMatrix p.n)(R:Bool→CMatrix p.n)(hd:d≤p.n)(t:Fin p.n)(bank:MachineState)
    (near:‖z t-D.μ t‖≤D.H⁻¹^(60*p.n)):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    QRPrefix le_rfl (fun i=>observedSource side (physicalX p.n a) (physicalW p.n a) (sortedPermutation lv i))
      (fun i=>2^orderedLevel lv i) Q (R side) →
    LowStoredAt D lv side d z pick 0 origin bank →
    squaredNormEstimate (selectedHeadValue D z pick lv R hd side t) (actualTargetNorm D (z t) (pick.rc t) (pick.lr t) side):=by
  intro lv cert stored
  let b:=lowSlotBase side
  let U:=rawMatrix bank.memory (bank.indices (b+1)) (p.n-d) 0
  let C:=rawMatrix bank.memory (bank.indices (b+4)) 0 p.n
  let Y:=NLARootBatch.ExactHead.coordinates (sortedPoles D lv side) (orientedNodes side z) (NLARootBatch.ExactHead.sortedSource D lv side)
    (selectedCoordinates D z pick side)
  obtain ⟨_,_,_,_,_,_,_,factor,_,_,_,targets,_⟩:=stored.read
  have yz(i:Fin (p.n-d)):Y (lowSortedIndex d i) t=0:=by
    have eq:=factored_low_coordinates D z pick lv side U _ C factor targets t i
    change _=Y (lowSortedIndex d i) t at eq
    rw [←eq]
    change (∑u:Fin 0,U i u*C u t)/_=0
    simp
  have zero:(WithLp.toLp 2 (fun i:Fin (p.n-d)=>Y (lowSortedIndex d i) t):EuclideanSpace ℂ (Fin (p.n-d)))=0:=by
    ext i;exact yz i
  let H:=headSquares p.n d (R side) Y hd t
  let K:=‖columnMap (R side) (WithLp.toLp 2 (fun i=>Y i t))‖
  let P:=actualTargetNorm D (z t) (pick.rc t) (pick.lr t) side
  have split:K^2=H+0^2:=by
    have eq:=exact_head_tail_norm_square (R side) Y hd (fun i j l=>cert.upper l) t
    rw [zero,map_zero,norm_zero] at eq
    exact eq
  have qr:|K-P|≤P/10000:=(actual_coordinate_norm_comparison obs flag D z pick X W side Q (R side) cert t).2
  have pos:0<P:=matched_norm_positive D z pick t near side
  have h0:0≤H:=by unfold H headSquares;exact Finset.sum_nonneg (fun i _=>Complex.normSq_nonneg _)
  have good:=measured_head_and_tail_scalar H 0 0 K P 0 h0 le_rfl le_rfl (norm_nonneg _) pos.le split qr
    (by simp;positivity) (by simp;positivity)
  have zhead:squaredNormEstimate H P:=by simpa only [add_zero] using good
  cases side <;>exact zhead
end NLARootBatch.MomentGeometry
end
