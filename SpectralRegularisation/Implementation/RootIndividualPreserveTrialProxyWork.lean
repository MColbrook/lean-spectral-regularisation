module

public import SpectralRegularisation.Implementation.RootIndividualPackedSourceWork
public import SpectralRegularisation.Implementation.RootIndividualOriginalClockDataWork
public import SpectralRegularisation.Implementation.RootIndividualMatchedCorrectionWork

@[expose] public section

/-! The raw trial and error proxy survive normalization and the complete
implicit root computation at the two original physical addresses. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootFirstIndividualUpdate NLARootIndividualCoordinateCall
  NLAMatrixMemoryRefinement NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidateMatrixPrefix
  NLAFFTClientStoredCandidatePrefix NLANaturalIndexCode
open scoped Matrix.Norms.L2Operator

theorem packed_update {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    {be : UniformBackend} {p : Parameters} {ticks arena Ab A j : ℕ} {A0 : CMatrix p.n} {δ : ℝ} {seed : Program}
    {sel dirs pi ini a b f : MachineState} {z : ℂ} {t : ℕ}
    (h : NLARootFirstIndividualPhase.Result be p.n A0 δ seed p sel dirs pi ini a ticks arena Ab A j z)
    (ex : execute (pairProgram sch) t {a with pc:=0}=some b) (hh : Halted (pairProgram sch) b)
    (cl : Columns p.n {b with pc:=0} f) :
    let g:=packed f
    let E:=((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n ini
    g.indices 127205+2*p.n*p.n≤g.indices 31 ∧ g.indices 111013+2*p.n*p.n≤g.indices 31 ∧
    rawMatrix g.memory (g.indices 127205) p.n p.n=NLARootFirstIndividualPencil.B p.n ini+E ∧
    rawMatrix g.memory (g.indices 111013) p.n p.n=E := by
  intro g E
  obtain ⟨_,u,eu,hu,_,_,_,mid,ending,_,trial,proxy,_⟩:=advance_from_phase sch hq h
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ eu ex hu hh).2
  subst u
  have bp : g.indices 127205=b.indices 127205:=(packed_high f _ (by decide) (by decide)).trans (cl.high _ (by decide) (Or.inl (by decide)))
  have ep : g.indices 111013=b.indices 111013:=(packed_high f _ (by decide) (by decide)).trans (cl.high _ (by decide) (Or.inl (by decide)))
  have endp:=(packed_words f).2.2.2.2.2.2.2.2.2.2.1
  have high : b.indices 31≤g.indices 31:=by
    have grow : g.indices 31=b.indices 31+2*p.n+2*p.n+4:=endp.trans cl.ending
    omega
  have pm:= (preserved f p.n {b with pc:=0} cl).1
  have pref : Prefix (b.indices 31) b g:=fun i hi=>(pm i (by change i<b.indices 31+2*p.n+2*p.n;omega)).trans (cl.memory i (Or.inl hi))
  rw [bp,ep,Nat.mul_assoc]
  have bs : b.indices 127205+2*(p.n*p.n)≤b.indices 31:=by omega
  have et : b.indices 111013+2*p.n*p.n≤b.indices 31:=by simpa only [Nat.mul_assoc] using ending
  refine ⟨bs.trans high,ending.trans high,?_,?_⟩
  · rw [rawMatrix_prefix _ _ _ _ b g pref (by simpa only [Nat.mul_assoc] using bs),NLARootInitialCandidateFrames.raw_square]
    exact trial
  · rw [rawMatrix_prefix _ _ _ _ b g pref et,NLARootInitialCandidateFrames.raw_square]
    exact proxy

theorem root_update {n : ℕ} {g rt : MachineState}
    (root : NLALocalIterationImplicitReference.Result (NLARootAdoptionPrecisionProgram.prepared {g with pc:=0}) rt)
    (ntr : g.indices 127205+2*n*n≤g.indices 31) (npr : g.indices 111013+2*n*n≤g.indices 31) :
    let c:=candidateReady rt
    c.indices 127205+2*n*n≤rt.indices 31 ∧ c.indices 111013+2*n*n≤rt.indices 31 ∧
    rawMatrix c.memory (c.indices 127205) n n=rawMatrix g.memory (g.indices 127205) n n ∧
    rawMatrix c.memory (c.indices 111013) n n=rawMatrix g.memory (g.indices 111013) n n := by
  intro c
  have rh:=NLARootAdoptionRootFrames.high_indices root
  have low : Prefix (g.indices 31) g rt:=NLARootAdoptionRootFrames.memory_prefix root
  have grow:=NLARootAdoptionRootFrames.frontier_le root
  have cm : c.memory=rt.memory:=(candidate_exec rt).2.2
  have p1 : c.indices 127205=g.indices 127205:=by
    apply Eq.trans _ (rh 127205 (by decide))
    apply run_index_outside
    decide
  have p2 : c.indices 111013=g.indices 111013:=by
    apply Eq.trans _ (rh 111013 (by decide))
    apply run_index_outside
    decide
  rw [p1,p2,cm]
  exact ⟨ntr.trans grow,npr.trans grow,rawMatrix_prefix _ _ _ _ _ _ low ntr,rawMatrix_prefix _ _ _ _ _ _ low npr⟩

end NLARootIndividualReference
end
