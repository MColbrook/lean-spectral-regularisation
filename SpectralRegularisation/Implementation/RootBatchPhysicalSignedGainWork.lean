module

public import SpectralRegularisation.Implementation.RootBatchMatchedTruePencilWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalRealisedSetWork
public import SpectralRegularisation.Implementation.RootBatchRankOneProxyMismatchWork
public import SpectralRegularisation.Implementation.RootBatchMarkedGainWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialOuterCapsWork

@[expose] public section

/-! Potential increase and proxy error for the actual and nominal
directions of a signed batch step. The simple analysis pencil uses the
same matched labels as the executed root and candidate computations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Gather
open WithLp DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate
  NLAResolventVectorAccuracy NLASpectralBounds NLAPolynomialProjectorBounds NLARootLocalStagePotential NLADegreeOneStationaryCount
open scoped Matrix.Norms.L2Operator

theorem realised_gain (p : Parameters) (D : SourceData p.n 1 1) (E : CMatrix p.n) (z : Fin p.n→ℂ)
    (a f : MachineState) (data : GatherInput p D z a) (mass : PhysicalMass p D z a f)
    (u v : EuclideanSpace ℂ (Fin p.n)) (left : ‖physicalU p.n a f-u‖≤signEps p.n p.L)
    (right : ‖physicalV p.n a f-v‖≤signEps p.n p.L) (fast : accelerated p)
    (number : a.indices 107700=paperM p.n p.depth) (A : ℕ) (c τ : ℂ)
    (phase : PhaseChoice p ⟨D.B,E⟩ (rankDirection u v) (rankDirection (physicalU p.n a f) (physicalV p.n a f)) A c τ) :
    potential p (phasePoint p ⟨D.B,E⟩ (rankDirection u v) (rankDirection (physicalU p.n a f) (physicalV p.n a f)) τ)≥
      potential p ⟨D.B,E⟩+(paperM p.n p.depth:ℝ)/25 ∧
    frob (((p.radius:ℂ)*τ) • rankDirection u v-((p.radius:ℂ)*τ) • rankDirection (physicalU p.n a f) (physicalV p.n a f))≤eta p := by
  obtain ⟨P,b,e,pu,pv,project⟩:=matched_pencil D (fun j=>u j) (fun j=>v j)
  obtain ⟨S,sz,un,vn,marks⟩:=physical_realised_set p D z a f data mass u v left right
  obtain ⟨_,_,nu,nv,_⟩:=physical_projector_set p D z a f data mass
  have cap:=outer_frobenius_cap (fun j=>physicalU p.n a f j) (fun j=>physicalV p.n a f j)
    (show ‖physicalU p.n a f‖≤1 by linarith) (show ‖physicalV p.n a f‖≤1 by linarith)
  have good (i : Fin p.n) (hi : i∈S) : 4*nearestGap P.eigenvals i<
      (p.radius/16)*‖projectorOverlap (basisProjector P.X P.W i) P.u P.v‖:=by
    obtain ⟨large,sign⟩:=marks i hi
    rw [e,project i,pu,pv]
    apply flag_implies_marked p (estimate:=4*trueRatio D i)
      (nearestGap_positive_attained_minimum D.μ (current_roots_injective D) i (fin_has_other_index p.order i)).1
      (by rfl) (by linarith) sign
  rw [number] at sz
  have gain:=batch_gain p fast P E _ S A c τ (by simpa only [pu] using un) (by simpa only [pv] using vn)
    cap sz good (by simpa only [b,pu,pv,rankDirection] using phase)
  refine ⟨?_,phase_mismatch p ⟨D.B,E⟩ _ _ _ _ A c τ phase left right un nv⟩
  simpa only [b,pu,pv,rankDirection] using gain

end NLARootBatch.Gather
end
