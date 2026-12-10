module

public import SpectralRegularisation.Implementation.RootRepeatedPriorWordsWork
public import SpectralRegularisation.Implementation.RootIndividualPackedSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend NLARootLocalStagePotential
  NLAIndividualMatrixVector NLARootFirstIndividualGain NLARootFirstIndividualUpdate NLARootLiteralFirstSelection
  NLARootIndividualCoordinateCall NLARootOldPoleOneColumn NLAResolventTrueVectors NLAMatrixMemoryRefinement
  NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator

theorem repeated_packed_located {p : Parameters} {ref : NLADegreeOneStationaryCount.SimpleMatrixPencil p.n}
    {row : Fin p.n→ℂ} {tr f : MachineState} (prior : PriorWords ref row (packed f)) (cl : Columns p.n {tr with pc:=0} f)
    (D : SourceData p.n 1 1) (dx : D.X₀=ref.X) (dw : D.W₀=ref.W) (dl : D.eigenvals=ref.eigenvals)
    (dq : D.Q=column (readVector p.n f.memory (f.indices 128311))) (ds : D.S=column (readVector p.n f.memory (f.indices 128312)))
    (df : D.F=scalarCore (rawScalar f*(f.registers 128320:ℂ)*(f.registers 128321:ℂ))) :
    Located D (packed f) :=by
  let g:=packed f
  obtain ⟨wp,_,scaled⟩:=preserved f p.n {tr with pc:=0} cl
  have q0:=packed_high f 128311 (by decide) (by decide)
  have s0:=packed_high f 128312 (by decide) (by decide)
  have f0:=packed_high f 128314 (by decide) (by decide)
  have endp:=(packed_words f).2.2.2.2.2.2.2.2.2.2.1
  have en : g.indices 31=tr.indices 31+2*p.n+2*p.n+4:=endp.trans cl.ending
  have qpre : f.indices 128311+2*p.n ≤ tr.indices 31+2*p.n+2*p.n:=by rw [cl.qptr];change tr.indices 31+_≤_;omega
  have spre : f.indices 128312+2*p.n ≤ tr.indices 31+2*p.n+2*p.n:=by rw [cl.sptr]
  have qp:=NLAIndividualAllocatedDirectionsState.vector_prefix p.n _ _ f.memory g.memory qpre wp
  have sp:=NLAIndividualAllocatedDirectionsState.vector_prefix p.n _ _ f.memory g.memory spre wp
  change Located D g
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [dl];exact prior.nodes
  · rw [q0,column_words,qp,dq]
  · rw [f0,core_view,scaled,df]
  · rw [s0,column_words,sp,ds]
  · rw [NLARootInitialCandidateFrames.raw_square,dx];exact prior.x
  · rw [NLARootInitialCandidateFrames.raw_square,dw];exact prior.w
  · exact prior.ls
  · rw [q0,en];omega
  · rw [f0,en,cl.scaled]
  · rw [s0,en];omega
  · simpa only [Nat.mul_assoc] using prior.xs
  · simpa only [Nat.mul_assoc] using prior.ws

end NLARootIndividualReference
end
