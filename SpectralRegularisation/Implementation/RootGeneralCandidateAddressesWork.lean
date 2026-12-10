module

public import SpectralRegularisation.Implementation.RootGeneralCandidateExecutionWork
public import SpectralRegularisation.Implementation.RootGeneralCandidateSourceFrameWork

@[expose] public section

/-! Retain the computed source-address cache through the complete four-stage program. Every original live array remains readable below the returned frontier. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAResolventTrueVectors
  NLAFFTClientResolventStoredSourceData NLASourceDiagonalisationAccuracy

theorem program_with_addresses {q R n r s lambda Q F S query X W B : ℕ}
    (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q) (D : SourceData n r s)
    (a : MachineState) (hp : a.pc=0) (inputs : NLALocalIterationCandidateData.Inputs n r s lambda Q F S query X W B a)
    (stored : Stored D lambda Q F S X W a) (live : Live n r s lambda Q F S query X W B)
    (oldSimple : Function.Injective D.eigenvals)
    (acc : ∀ j,‖vectorWords n a.memory query j-D.μ j‖ ≤ D.H⁻¹^(60*n)) :
    ∃ (ticks : ℕ) (final raw norm : MachineState) (C : Choices D (vectorWords n a.memory query)),
      execute (program scheme) ticks a=some final ∧ Halted (program scheme) final ∧
      ticks ≤ NLALocalIterationCandidateProgram.clock q R n r s S query B+
        1200*(n+1)^2+NLARootStoredColumnDivision.clock r n+9 ∧
      ScaledState C final ∧ (∀ x,x<B → final.memory x=a.memory x) ∧
      NLALocalIterationCandidateData.Cache n r s lambda Q F S query X W B final ∧ B ≤ final.indices 31 ∧
      (∀ i, 125200 ≤ i → final.indices i=a.indices i) ∧
      NLALocalIterationCandidateData.Result scheme n r s lambda Q F S query X W B a raw ∧
      NormalizedResult n r s {raw with pc:=0} norm D (vectorWords n a.memory query) C ∧ Coefficients C norm := by
  obtain ⟨t,u,b,c,C,eb,hb,bdata,tb,ec,hc,ub,cdata,cc⟩:=
    normalized_stages scheme hq D a hp inputs stored live oldSimple acc
  obtain ⟨v,e,f,ee,he,ef,hf,vb,sf,mf⟩:=
    scaled_stages (raw:={b with pc:=0}) bdata.right_rank bdata.left_rank cdata cc
  obtain ⟨cacheFrame,highFrame,divGrow⟩:=scale_source_frame (raw:={b with pc:=0}) bdata.right_rank cdata cc ee ef hf
  let ticks:=t+1+(u+1+(5+1+(v+1+0)))
  have ha0 : {a with pc:=0}=a := by rw [←hp]
  have eb0 : execute (NLALocalIterationCandidateProgram.candidateProgram scheme) t {a with pc:=0}=some b := ha0.symm ▸ eb
  have trace : ChainExecution (sources scheme) a ticks f :=
    .cons _ _ a b f t _ eb0 hb (.cons _ _ b c f u _ ec hc
      (.cons _ _ c e f 5 _ ee he (.cons _ [] e f f v 0 ef hf (.nil f))))
  have hex:=NLARootChargedChainEndpoint.chain_executes (sources scheme) (size scheme)
    (by simp [sources]) a f ticks hp trace
  have hB : B ≤ b.indices 31 := bdata.frontier.symm ▸ NLALocalIterationCandidateGeometry.source_le_live n r s S B
  have grow : b.indices 31 ≤ c.indices 31 := by
    rw [cdata.frontier,cdata.end_pointer]
    change b.indices 31 ≤ b.indices 31+8*(n*n)+2*n
    omega
  have cacheIdx (i : ℕ) (hi : 113700 ≤ i) (hj : i < 113800) : f.indices i=b.indices i :=
    (cacheFrame i hi hj).trans (cdata.indices i (by omega) (Or.inr (by omega)) (Or.inl (by omega))
      (by omega) (by omega) (by omega) (by omega))
  have cache : NLALocalIterationCandidateData.Cache n r s lambda Q F S query X W B f :=
    ⟨(cacheIdx 113700 (by decide) (by decide)).trans bdata.cached.n_eq,
      (cacheIdx 113701 (by decide) (by decide)).trans bdata.cached.r_eq,
      (cacheIdx 113702 (by decide) (by decide)).trans bdata.cached.s_eq,
      (cacheIdx 113703 (by decide) (by decide)).trans bdata.cached.lambda_eq,
      (cacheIdx 113704 (by decide) (by decide)).trans bdata.cached.Q_eq,
      (cacheIdx 113705 (by decide) (by decide)).trans bdata.cached.F_eq,
      (cacheIdx 113706 (by decide) (by decide)).trans bdata.cached.S_eq,
      (cacheIdx 113707 (by decide) (by decide)).trans bdata.cached.z_eq,
      (cacheIdx 113708 (by decide) (by decide)).trans bdata.cached.X_eq,
      (cacheIdx 113709 (by decide) (by decide)).trans bdata.cached.W_eq,
      (cacheIdx 113710 (by decide) (by decide)).trans bdata.cached.B_eq,
      (cacheIdx 113799 (by decide) (by decide)).trans bdata.cached.zero_eq⟩
  have high (i : ℕ) (hi : 125200 ≤ i) : f.indices i=a.indices i :=
    (highFrame i hi).trans ((cdata.indices i (by omega) (Or.inr (by omega)) (Or.inr (by omega))
      (by omega) (by omega) (by omega) (by omega)).trans (bdata.indices i (by omega) (Or.inr (by omega))))
  refine ⟨ticks,{f with pc:=size scheme},b,c,C,hex,program_halted _ _ rfl,?_,?_,?_,
    ⟨cache.n_eq,cache.r_eq,cache.s_eq,cache.lambda_eq,cache.Q_eq,cache.F_eq,cache.S_eq,cache.z_eq,
      cache.X_eq,cache.W_eq,cache.B_eq,cache.zero_eq⟩,hB.trans (grow.trans divGrow),high,bdata,cdata,cc⟩
  · dsimp [ticks]
    omega
  · exact ⟨sf.dimension,sf.right_rank,sf.left_rank,sf.scaled,sf.scaled_live,sf.basis,sf.basis_live,sf.estimates⟩
  · intro x hx
    exact (mf x (hx.trans_le (hB.trans grow))).trans
      ((cdata.memory x (Or.inl (hx.trans_le hB))).trans (bdata.memory_prefix x hx))

end NLARootGeneralCandidate
end
