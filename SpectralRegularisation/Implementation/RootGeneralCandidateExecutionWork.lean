module

public import SpectralRegularisation.Implementation.RootGeneralCandidateNormalizedStagesWork
public import SpectralRegularisation.Implementation.RootGeneralCandidateScaledStagesWork

@[expose] public section

/-! Uniform general-rank adoption prefix with charged control transfers. From
the original stored arrays, the program computes a normalized basis and its
scaled right displacement generator, preserves the original live memory, and
retains the full intermediate raw and normalization meanings. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAResolventTrueVectors
  NLAFFTClientResolventStoredSourceData NLASourceDiagonalisationAccuracy

theorem program_correct {q R n r s lambda Q F S query X W B : ℕ}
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
      NLALocalIterationCandidateData.Result scheme n r s lambda Q F S query X W B a raw ∧
      NormalizedResult n r s {raw with pc:=0} norm D (vectorWords n a.memory query) C ∧ Coefficients C norm := by
  obtain ⟨t,u,b,c,C,eb,hb,bdata,tb,ec,hc,ub,cdata,cc⟩:=
    normalized_stages scheme hq D a hp inputs stored live oldSimple acc
  obtain ⟨v,e,f,ee,he,ef,hf,vb,sf,mf⟩:=
    scaled_stages (raw:={b with pc:=0}) bdata.right_rank bdata.left_rank cdata cc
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
  refine ⟨ticks,{f with pc:=size scheme},b,c,C,hex,program_halted _ _ rfl,?_,?_,?_,bdata,cdata,cc⟩
  · dsimp [ticks]
    omega
  · exact ⟨sf.dimension,sf.right_rank,sf.left_rank,sf.scaled,sf.scaled_live,sf.basis,sf.basis_live,sf.estimates⟩
  · intro x hx
    exact (mf x (hx.trans_le (hB.trans grow))).trans
      ((cdata.memory x (Or.inl (hx.trans_le hB))).trans (bdata.memory_prefix x hx))

end NLARootGeneralCandidate
end
