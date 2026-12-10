module

public import SpectralRegularisation.Implementation.RootGeneralCandidateGuardsWork
public import SpectralRegularisation.Implementation.RootGeneralCandidateCoefficientsWork

@[expose] public section

/-! Run the raw candidate and the positive normalization on the same arrays.
Selections, raw vectors, positive factors and the basis are all produced by
the two fixed programs. The accuracy and simplicity premises describe the
old reference and matched query data at this internal iteration. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open DeterministicSpectralRegularisation NLAResolventVectorAccuracy NLAResolventTrueVectors NLASourceDiagonalisationAccuracy
  NLAFFTClientResolventStoredSourceData NLALocalIterationCandidateProgram

theorem normalized_stages {q R n r s lambda Q F S query X W B : ℕ}
    (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q) (D : SourceData n r s)
    (a : MachineState) (hp : a.pc=0) (inputs : NLALocalIterationCandidateData.Inputs n r s lambda Q F S query X W B a)
    (stored : Stored D lambda Q F S X W a) (live : Live n r s lambda Q F S query X W B)
    (oldSimple : Function.Injective D.eigenvals)
    (acc : ∀ j,‖vectorWords n a.memory query j-D.μ j‖ ≤ D.H⁻¹^(60*n)) :
    ∃ (t u : ℕ) (b c : MachineState) (C : Choices D (vectorWords n a.memory query)),
      execute (candidateProgram scheme) t a=some b ∧ Halted (candidateProgram scheme) b ∧
      NLALocalIterationCandidateData.Result scheme n r s lambda Q F S query X W B a b ∧
      t ≤ clock q R n r s S query B ∧
      execute NLARootCandidateNormalizationCaller.program u {b with pc:=0}=some c ∧
      Halted NLARootCandidateNormalizationCaller.program c ∧ u ≤ 1200*(n+1)^2 ∧
      NormalizedResult n r s {b with pc:=0} c D (vectorWords n a.memory query) C ∧ Coefficients C c := by
  obtain ⟨gn,gz,ga⟩:=raw_guards D a stored oldSimple acc
  obtain ⟨t,b,eb,hb,_,bdata,bt⟩:=NLALocalIterationCandidateExecution.candidateProgram_correct
    scheme hq n r s lambda Q F S query X W B a hp inputs live.nodes live.q live.f live.leftFactor
    live.query live.x live.w gn gz ga
  obtain ⟨p,wr,_,hr,hl,hbr,hbl⟩:=physical_selection D stored live bdata
  have wm : ∀ i j : Fin n,NLAMatrixMemoryRefinement.readMatrix b.memory (b.indices 15) n i j=
      sourceRight D (vectorWords n a.memory query j) (p.rc j) i 0 := by
    intro i j
    rw [NLARootSeedDualRowsMeaning.readMatrix_entry]
    exact wr i j
  obtain ⟨u,c,C,same,ec,hc,_,ut,cd⟩:=normalization_boundary n r s {b with pc:=0} rfl
    bdata.dimension bdata.right_live bdata.left_live D _ p wm acc
  exact ⟨t,u,b,c,C,eb,hb,bdata,bt,ec,hc,ut,cd,normalized_coefficients same cd hr hl hbr hbl⟩

end NLARootGeneralCandidate
end
