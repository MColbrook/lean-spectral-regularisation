module

public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalHeadTailEstimateWork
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
theorem observed_head_and_tail_estimate {p:Parameters}{r l k d j τ m:ℕ}{A base:CMatrix p.n}
    {a ready chosen origin:MachineState}(obs:RoundObservation p A base j a ready chosen)(flag:chosen.indices 114016=2)
    (D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(X:D.X₀=physicalX p.n a)(W:D.W₀=physicalW p.n a)
    (side:Bool)(Q:CMatrix p.n)(R:Bool→CMatrix p.n)(hd:d≤p.n)(t:Fin p.n)(bank f:MachineState)
    (near:‖z t-D.μ t‖≤D.H⁻¹^(60*p.n)):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let P:=actualTargetNorm D (z t) (pick.rc t) (pick.lr t) side
    let x:=fun i:Fin (p.n-d)=>sortedPoles D lv side (lowSortedIndex d i)
    let pt:=orientedNodes side z t
    let b:=lowSlotBase side
    let U:=rawMatrix bank.memory (bank.indices (b+1)) (p.n-d) k
    let C:=rawMatrix bank.memory (bank.indices (b+4)) k p.n
    let coeff:=f.indices (187530+planeOffset side)+2*(t.val*m)
    let gram:=f.indices (187531+planeOffset side)+2*(t.val*(m*m))
    QRPrefix le_rfl (fun i=>observedSource side (physicalX p.n a) (physicalW p.n a) (sortedPermutation lv i))
      (fun i=>2^orderedLevel lv i) Q (R side) →
    LowStoredAt D lv side d z pick k origin bank →
    (∀i:Fin (p.n-d),2^orderedLevel lv (lowSortedIndex d i)≤τ) →
    f.memory (f.indices (leasedSlot side)+t.val)=selectedHeadValue D z pick lv R hd side t →
    |(quadraticForm (tailBankMatrix (v:=m) f.memory gram) (tailBankWeights f.memory coeff)).re-
      vectorSquare (fun i=>∑j,subTail d (R side) i j*expandedCoordinate x U (fun u=>C u t) pt (τ+14) (taylorDepth τ p.n) j)|<P^2/1000 →
    squaredNormEstimate (headAndTail side m t.val f) P:=by
  intro lv P x pt b U C coeff gram cert stored small head quad
  let Y:=NLARootBatch.ExactHead.coordinates (sortedPoles D lv side) (orientedNodes side z) (NLARootBatch.ExactHead.sortedSource D lv side)
    (selectedCoordinates D z pick side)
  obtain ⟨_,_,_,_,_,_,_,factor,_,_,_,targets,_⟩:=stored.read
  have trueLow(i:Fin (p.n-d)):lowCoordinate x U (fun u=>C u t) pt i=Y (lowSortedIndex d i) t:=
    factored_low_coordinates D z pick lv side U _ C factor targets t i
  have low(i:Fin (p.n-d)):‖lowCoordinate x U (fun u=>C u t) pt i‖≤(2:ℝ)^τ*P:=by
    rw [trueLow];exact observed_low_coordinate_budget obs flag D z pick X W side t small i
  obtain ⟨_,budget,_⟩:=sorted_rate_inputs obs flag
  have col:=triangular_column_norm_of_prefix (by have:=p.order;omega) _ (fun i=>Nat.one_le_pow _ _ (by decide)) budget
    (fun j=>(observed_source_norm obs side (sortedPermutation lv j)).2) cert
  have squ(j:Fin p.n):∑i:Fin p.n,‖(R side) i j‖^2≤16:=by
    let v:EuclideanSpace ℂ (Fin p.n):=WithLp.toLp 2 (fun i=>(R side) i j)
    have cb:‖v‖≤4:=col j
    have cap:‖v‖^2≤16:=by nlinarith only [cb,norm_nonneg v]
    rw [EuclideanSpace.norm_sq_eq] at cap;exact cap
  have qry:=actual_coordinate_norm_comparison obs flag D z pick X W side Q (R side) cert t
  have hdWord:f.memory (f.indices (headPort side)+t.val)=headSquares p.n d (R side) Y hd t:=by
    cases side <;>exact head
  exact physical_head_tail_estimate (R side) Y hd t P (matched_norm_positive D z pick t near side)
    x U (fun u=>C u t) pt side f trueLow low (fun i j h=>cert.upper h) squ qry.2 hdWord quad
end NLARootBatch.MomentGeometry
end
