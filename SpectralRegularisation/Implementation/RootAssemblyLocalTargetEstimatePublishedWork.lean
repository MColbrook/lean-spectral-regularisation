module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedTargetWordsEstimateWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSideRowIntervalsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSideBanksWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Packed
  NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision NLARootBatch.PrecisionGroups NLARootMixedQR
  NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLARootBatch.ExactHead NLARootBatch.OccupiedGroups
  NLARootBatch.MomentConstruction NLAResolventVectorAccuracy NLARootBatch.MomentEmbed NLARootBatch.LocalTarget
  NLALocalIterationMixedMomentContraction NLARootBatch.Gather NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator BigOperators
/-- Accuracy of one target and orientation, with the stored word statements supplied by the actual atlas, coefficient and Gram programs. -/
theorem estimate_published_target {p:Parameters}{r l k M j τ:ℕ}{A base:CMatrix p.n}
    {a ready chosen origin:MachineState}(obs:RoundObservation p A base j a ready chosen)(flag:chosen.indices 114016=2)
    (D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(X:D.X₀=physicalX p.n a)(W:D.W₀=physicalW p.n a)
    (values:D.eigenvals=physicalValues p.n a)(near:∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))(radB:‖D.B‖≤3/2)
    (side:Bool)(Q:CMatrix p.n)(R:Bool→CMatrix p.n)(t:Fin p.n)(bank entry f:MachineState)
    (atlasMem:ℕ→ℝ)(atlas coBank grBank:ℕ)(axes:ℕ→Axis)(pad:k≤M):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let d:=highCount (orderedLevel lv) τ
    let N:=p.n-d
    let P:=actualTargetNorm D (z t) (pick.rc t) (pick.lr t) side
    let x:=fun i:Fin N=>sortedPoles D lv side (lowSortedIndex d i)
    let pt:=orientedNodes side z t
    let b:=lowSlotBase side
    let U:=rawMatrix bank.memory (bank.indices (b+1)) N k
    let C:=rawMatrix bank.memory (bank.indices (b+4)) k p.n
    let cf:=fun u=>C u t
    let T:=τ+14
    let s:=taylorDepth τ p.n
    let G:=(T+1)*1681
    let cap:=M*s
    let m:=localMomentWidth T M s
    let coeff:=f.indices (187530+planeOffset side)+2*(t.val*m)
    let out:=f.indices (187531+planeOffset side)+2*(t.val*(m*m))
    let L:=subTail d (R side)
    QRPrefix le_rfl (fun i=>observedSource side (physicalX p.n a) (physicalW p.n a) (sortedPermutation lv i))
      (fun i=>2^orderedLevel lv i) Q (R side) → LowStoredAt D lv side d z pick k origin bank →
    f.memory (f.indices (leasedSlot side)+t.val)=selectedHeadValue D z pick lv R (high_count_le (orderedLevel lv) τ) side t →
    f.indices (targetCoefficientsPort side)=coBank → f.indices (targetGramPort side)=grBank →
    PublishedTargetWords x U cf pt T M s (targetCBase coBank m t.val) (targetGBase grBank m t.val) atlas atlasMem entry axes f.memory →
    (∀i j:ActiveAtlasTerm N k s T,i.active x pt → j.active x pt →
      ‖i.entry atlasMem atlas ((T+1)*N*(k*s)+N+1) ((T+1)*N*(k*s)) j-gramVectorPair (Lᴴ*L) (i.vector x U) (j.vector x U)‖
        ≤128*(N:ℝ)^2*((2:ℝ)^(momentPrecision τ p.n))⁻¹) →
    squaredNormEstimate (headAndTail side m t.val f) P:=by
  intro lv d N P x pt b U C cf T s G cap m coeff out L cert stored head co gr words entries
  have cptr:f.indices (187530+planeOffset side)=coBank:=by cases side <;>exact co
  have gptr:f.indices (187531+planeOffset side)=grBank:=by cases side <;>exact gr
  have cEq:coeff=targetCBase coBank m t.val:=by dsimp only [coeff];rw [cptr];rfl
  have gEq:out=targetGBase grBank m t.val:=by dsimp only [out,targetGBase];rw [gptr,Nat.mul_assoc]
  exact observed_target_words_estimate obs flag D z pick X W values near radB side Q R t bank entry f
    atlasMem atlas ((T+1)*N*(k*s)+N+1) ((T+1)*N*(k*s)) axes pad cert stored head words.axesData words.nearChoice
    entries (by change ∀e:LocalEntry,e.valid G cap → NLAPolynomialDegree.readComplex f.memory (localWord out G cap e) 0 = modelWord out G cap atlas _ axes atlasMem e;rw [gEq];exact words.gram)
    (by change ∀h,h≤T → ∀v,v<1681 → ∀u,u<M → ∀e,e<s → NLAPolynomialDegree.readComplex f.memory (blockOffset (levelOutput coeff M s h) v M s+2*(u*s)) e=paddedCoefficient x cf pt T h (queryLevelCell pt h v) u e;rw [cEq];exact words.coefficients)
    (by change entry.indices 190565=0 → NLAPolynomialDegree.readComplex f.memory (levelOutput coeff M s (T+1)) 0=0;rw [cEq];exact words.noSingleton)
    (by change ∀i:Fin N,firstFar pt (x i) T=none → NLAPolynomialDegree.readComplex f.memory (levelOutput coeff M s (T+1)) 0=singletonCoefficient x U cf pt i;rw [cEq];exact words.singleton)
end NLARootBatch.MomentGeometry
end
