module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedLowBudgetWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedFactorEnergyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Packed
  NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision NLARootBatch.PrecisionGroups NLARootMixedQR
  NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLARootBatch.ExactHead
  NLARootBatch.MomentConstruction NLAResolventVectorAccuracy NLALocalIterationMixedMomentContraction NLARootBatch.Gather
  NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator BigOperators
theorem stored_low_bounds {p:Parameters}{r l k d j τ:ℕ}{A base:CMatrix p.n}
    {a ready chosen origin:MachineState}(obs:RoundObservation p A base j a ready chosen)(flag:chosen.indices 114016=2)
    (D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(X:D.X₀=physicalX p.n a)(W:D.W₀=physicalW p.n a)
    (side:Bool)(t:Fin p.n)(bank:MachineState)(ptClose:‖z t-D.μ t‖≤D.H⁻¹^(60*p.n)):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let P:=actualTargetNorm D (z t) (pick.rc t) (pick.lr t) side
    let x:=fun i:Fin (p.n-d)=>sortedPoles D lv side (lowSortedIndex d i)
    let pt:=orientedNodes side z t
    let b:=lowSlotBase side
    let U:=rawMatrix bank.memory (bank.indices (b+1)) (p.n-d) k
    let C:=rawMatrix bank.memory (bank.indices (b+4)) k p.n
    LowStoredAt D lv side d z pick k origin bank →
    (∀i:Fin (p.n-d),2^orderedLevel lv (lowSortedIndex d i)≤τ) →
    (∀i,pt≠x i) → (∀i,‖x i‖≤2) → ‖pt‖≤2 →
    k≤p.n ∧ (∀i u,‖U i u‖≤2) ∧ (∀u,‖C u t‖≤8*Real.sqrt p.n*(2:ℝ)^τ*P) ∧
      (∀i,‖lowCoordinate x U (fun u=>C u t) pt i‖≤(2:ℝ)^τ*P):=by
  intro lv P x pt b U C stored bits apart pr zr
  obtain ⟨_,size,_,_,_,_,_,factor,_,col,_,targets,energy⟩:=stored.read
  have small(i:Fin (p.n-d)):‖lowCoordinate x U (fun u=>C u t) pt i‖≤(2:ℝ)^τ*P:=by
    rw [show lowCoordinate x U (fun u=>C u t) pt i=physicalCoordinates D z pick lv side t (lowSortedIndex d i) from
      factored_low_coordinates D z pick lv side U _ C factor targets t i]
    exact observed_low_coordinate_budget obs flag D z pick X W side t bits i
  have id:U*C=lowNumerator D lv side d*originalCofactorMatrix side D z pick:=by
    dsimp only [U,C,b]
    rw [targets,factor,Matrix.mul_assoc]
  have es:vectorSquare (fun u=>C u t)≤4*vectorSquare (fun i=>∑u:Fin k,U i u*C u t):=by
    change _≤4*vectorSquare (fun i=>(U*C) i t)
    rw [id];exact energy t
  exact ⟨(size.trans (min_le_left _ _)).trans (Nat.sub_le _ _),observed_factor_entries U (fun i=>(col i).2),
    observed_factor_energy (Nat.sub_le _ _) x U (fun u=>C u t) pt τ P (matched_norm_positive D z pick t ptClose side).le
      apart pr zr small es,small⟩
end NLARootBatch.MomentGeometry
end
