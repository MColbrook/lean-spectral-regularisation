module

public import SpectralRegularisation.Implementation.RootIndividualCandidateLayoutWork
public import SpectralRegularisation.Implementation.RootAdoptionRootFramesWork

@[expose] public section

/-! Transport the normalized low-rank source through the actual root
solver and its argument setter. The new buffer at 96081 supplies the
queries, and all six old source spans are below the preserved frontier. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors
  NLARootIndividualCoordinateCall NLARootGeneralCandidate NLAFFTClientStoredCandidatePrefix
  NLAFFTClientStoredCandidateMatrixPrefix NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseCanonicalData

structure Located {n : ℕ} (D : SourceData n 1 1) (a : MachineState) : Prop where
  stored : Stored D (a.indices 120004) (a.indices 128311) (a.indices 128314) (a.indices 128312)
    (a.indices 120002) (a.indices 120003) a
  lambda : a.indices 120004+2*n ≤ a.indices 31
  q : a.indices 128311+2*n ≤ a.indices 31
  f : a.indices 128314+2 ≤ a.indices 31
  s : a.indices 128312+2*n ≤ a.indices 31
  x : a.indices 120002+2*n*n ≤ a.indices 31
  w : a.indices 120003+2*n*n ≤ a.indices 31

theorem located_data {n : ℕ} {D : SourceData n 1 1} {a out : MachineState} (dim : a.indices 0=n)
    (h : NLALocalIterationImplicitReference.Result (NLARootAdoptionPrecisionProgram.prepared {a with pc:=0}) out)
    (l : Located D a) :
    let state:=candidateReady out
    NLALocalIterationCandidateData.Inputs n 1 1 (a.indices 120004) (a.indices 128311) (a.indices 128314) (a.indices 128312)
      (out.indices 96081) (a.indices 120002) (a.indices 120003) (out.indices 31) state ∧
    Stored D (a.indices 120004) (a.indices 128311) (a.indices 128314) (a.indices 128312) (a.indices 120002) (a.indices 120003) state ∧
    Live n 1 1 (a.indices 120004) (a.indices 128311) (a.indices 128314) (a.indices 128312) (out.indices 96081)
      (a.indices 120002) (a.indices 120003) (out.indices 31) := by
  intro state
  have d : out.indices 0=n:=h.dimension.trans ((NLARootAdoptionRootFrames.prepared_index a 0 (by decide) (by decide)).trans dim)
  have high:=NLARootAdoptionRootFrames.high_indices h
  have ih:=candidate_inputs out
  rw [d,high _ (by decide : 98012≤120004),high _ (by decide : 98012≤128311),
    high _ (by decide : 98012≤128314),high _ (by decide : 98012≤128312),high _ (by decide : 98012≤120002),
    high _ (by decide : 98012≤120003)] at ih
  have keep : Prefix (a.indices 31) a out:=NLARootAdoptionRootFrames.memory_prefix h
  have g:=NLARootAdoptionRootFrames.frontier_le h
  have space : out.indices 96081+2*n≤out.indices 31:=by
    rw [h.frontier]
    have hd : NLALocalIterationImplicitReference.order (NLARootAdoptionPrecisionProgram.prepared {a with pc:=0})=n:=
      (NLARootAdoptionRootFrames.prepared_index a 0 (by decide) (by decide)).trans dim
    rw [hd]
  refine ⟨ih,?_,⟨l.lambda.trans g,by simpa using l.q.trans g,by simpa using l.f.trans g,
    by simpa using l.s.trans g,space,l.x.trans g,l.w.trans g⟩⟩
  apply source_state_memory (a:=out) _ (candidate_exec out).2.2
  refine ⟨(nodeVector_prefix _ _ _ _ _ keep l.lambda).trans l.stored.nodes,?_,?_,?_,?_,?_⟩
  · exact (rawMatrix_prefix _ _ _ _ _ _ keep (by simpa using l.q)).trans l.stored.q
  · exact (rawMatrix_prefix _ _ _ _ _ _ keep (by simpa using l.f)).trans l.stored.f
  · exact (rawMatrix_prefix _ _ _ _ _ _ keep (by simpa using l.s)).trans l.stored.leftFactor
  · exact (rawMatrix_prefix _ _ _ _ _ _ keep l.x).trans l.stored.x
  · exact (rawMatrix_prefix _ _ _ _ _ _ keep l.w).trans l.stored.w

end NLARootIndividualReference
end
