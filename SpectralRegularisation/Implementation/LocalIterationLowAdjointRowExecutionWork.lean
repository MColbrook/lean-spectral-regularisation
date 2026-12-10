module

public import SpectralRegularisation.Implementation.LocalIterationLowAdjointCacheWork
public import SpectralRegularisation.Implementation.LocalIterationLowAdjointGeometryWork

@[expose] public section

/-! One actual rectangular output row, using a stride1 contiguous gather
buffer and the checked conjugation loop. The116xxx scratch is explicit. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowAdjointRowExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode NLAUniformMatrixScheduler
open NLALocalIterationLowAdjointProgram NLALocalIterationLowAdjointData
open NLALocalIterationLowAdjointCache NLALocalIterationLowAdjointGeometry

theorem row_correct (rows cols S T D i : ℕ) (initial : MachineState) (hp : initial.pc=0)
    (h : Cache rows cols S T D i initial) (hi : i < cols)
    (hs : S+2*(rows*cols)+2*cols <= T) (hb : T+2*rows <= D) :
    ∃ ticks final,execute bodyProgram ticks initial=some final ∧ Halted bodyProgram final ∧
      ticks <= bodyBound rows ∧ RowResult rows cols S T D i initial final := by
  let a:=run gatherAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct gatherAssignments {initial with pc:=0} rfl
  have h0 : Cache rows cols S T D i {initial with pc:=0}:=by exact {h with}
  obtain ⟨ha,hrows,hcols,hstride,hdstride,hsource,houtput,hdest⟩:=gather_values h0
  obtain ⟨tg,g,heG,hhG,_,htG,hCopied,_,_,_,_,hmG,hiG,hrG⟩:=
    NLAStridedRowCopyExecution.rowCopyProgram_correct rows 1 cols 1 (S+2*i) T {a with pc:=0}
      rfl hrows hcols hstride hdstride hsource houtput (by omega) (by decide)
      (Or.inl (gather_separate rows cols S T i hi hs))
  have hg : Cache rows cols S T D i g:=Cache.transfer ha (fun k hk=>hiG k (by unfold Protected at hk;omega))
  have hdestG : g.indices 119057=D+2*(i*rows):=(hiG _ (by decide)).trans hdest
  let b:=run conjugateAssignments {g with pc:=0}
  obtain ⟨heB,hhB,_⟩:=program_correct conjugateAssignments {g with pc:=0} rfl
  have hg0 : Cache rows cols S T D i {g with pc:=0}:=by exact {hg with}
  obtain ⟨hc,hcounter⟩:=conjugate_values hg0 hdestG
  have hc0 : NLALocalIterationMixedMomentConjugateData.Cache rows T (D+2*(i*rows)) {b with pc:=0}:=by exact {hc with}
  obtain ⟨tc,c,heC,hhC,htC,hrC⟩:=NLALocalIterationMixedMomentConjugateLoop.conjugateProgram_correct
    rows T (D+2*(i*rows)) {b with pc:=0} rfl hc0 hcounter (by omega)
  have hmA : a.memory=initial.memory:=run_memory _ _
  have hmB : b.memory=g.memory:=run_memory _ _
  have hResult : RowResult rows cols S T D i initial c := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro j
      have hBuffer:=copied_word rows cols S T i a.memory g.memory hCopied j
      rw [hmA] at hBuffer
      have hw:=hrC.words j.val j.isLt
      rw [hmB,hBuffer] at hw
      exact (NLAGeneralRectangularProductWords.read_shift c.memory D (i*rows) j.val).symm.trans hw
    · intro x hxT hxD
      exact (hrC.memory x hxD).trans
        ((congrFun hmB x).trans ((hmG x (by simpa only [Nat.mul_one,Nat.mul_comm] using hxT)).trans (congrFun hmA x)))
    · intro k hk
      exact (hrC.indices k (by unfold Protected at hk;omega) (by unfold Protected at hk;omega)).trans
        ((conjugate_protected {g with pc:=0} k (by unfold Protected at hk;omega)).trans
        ((hiG k (by unfold Protected at hk;omega)).trans (gather_protected {initial with pc:=0} k hk)))
    · intro k hk
      exact (hrC.indices k (by unfold Outside at hk;omega) (by unfold Outside at hk;omega)).trans
        ((conjugate_outside {g with pc:=0} k hk).trans
        ((hiG k (by unfold Outside at hk;omega)).trans (gather_outside {initial with pc:=0} k hk)))
    · intro k hk
      exact (hrC.registers k hk).trans
        ((congrFun (run_reals conjugateAssignments {g with pc:=0}) k).trans
        ((hrG k (by omega)).trans (congrFun (run_reals gatherAssignments {initial with pc:=0}) k)))
  let ticks:=11+1+(tg+1+(7+1+(tc+1+0)))
  have hTrace : ChainExecution bodySources initial ticks c:=
    .cons _ _ initial a c 11 _ heA hhA
      (.cons _ _ a g c tg _ heG hhG
      (.cons _ _ g b c 7 _ heB hhB (.cons _ [] b c c tc 0 heC hhC (.nil c))))
  refine ⟨ticks,{c with pc:=bodySize},body_chain_executes initial c ticks hp hTrace,
    body_halted _ rfl,?_,?_⟩
  · dsimp [ticks,bodyBound]
    omega
  · exact {hResult with}

end NLALocalIterationLowAdjointRowExecution
end
