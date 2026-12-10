module

public import SpectralRegularisation.Implementation.RootOldPolePhysicalSourceWork
public import SpectralRegularisation.Implementation.RootPaperDyadicRadiusRuntimeWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! One fixed executed radius/initializer composition. SeedFacts and the
phase rank bounds are intermediate invariants to be produced by the
preceding literal-input seed/phase program. All radius/scalar/vector/
matrix stages and both compiler transfers are charged here. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleRadiusRuntime
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootOldPoleSeedFacts NLARootOldPoleInitialRuntime
open scoped Matrix.Norms.L2Operator

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [NLARootPaperDyadicRadius.radiusProgram,
    NLARootOldPoleInitialRuntimeProgram.initialRuntimeProgram scheme]

def size {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ :=
  ((sources scheme).map List.length).sum

def program {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (size scheme)++[.halt]

theorem program_halted {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hp : s.pc=size scheme) : Halted (program scheme) s := by
  have h:=instruction_at_prefix (chainCode (sources scheme) 0 (size scheme)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,program,hp,size] using h

theorem radius_seed_facts {n : ℕ} {initial radius : MachineState} {A Xold Yold : CMatrix n}
    (f : SeedFacts n initial A Xold Yold)
    (h : NLARootPaperDyadicRadius.Result initial radius) :
    SeedFacts n {radius with pc:=0} A Xold Yold := by
  apply SeedFacts.transfer (new:={radius with pc:=0}) f h.memory _ (h.reals 90000 (by decide))
  intro i hi
  have hSmall : i < 107701 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  exact h.indices i (by omega) (by omega)

theorem program_correct {n q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (initial : MachineState) (hp : initial.pc=0) (A Xold Yold : CMatrix n)
    (f : SeedFacts n initial A Xold Yold)
    (hm : 1 ≤ initial.indices 107700) (hmn : initial.indices 107700 ≤ n) :
    ∃ ticks final radius,
      execute (program scheme) ticks initial=some final ∧ Halted (program scheme) final ∧
      ticks ≤ (NLARootOldPoleOuterProduct.coefficient q R+3000)*(n+1)^2+
        200*(initial.indices 91010+1)+2 ∧
      radius.pc=0 ∧ NLARootPaperDyadicRadius.Result initial radius ∧
      SeedFacts n radius A Xold Yold ∧
      NLARootOldPoleInitialRuntime.Result q R radius final ∧
      ∃ D : NLAResolventTrueVectors.SourceData n 1 1,
        D.B=NLAMatrixMemoryRefinement.readMatrix final.memory (final.indices 21) n ∧
        D.X₀=NLAMatrixMemoryRefinement.readMatrix final.memory (final.indices 19) n ∧
        D.W₀=NLAMatrixMemoryRefinement.readMatrix final.memory (final.indices 20) n ∧
        D.eigenvals=NLAIndividualMatrixVector.readVector n final.memory (final.indices 15) ∧
        D.Q=NLARootOldPoleOneColumn.column (NLAIndividualMatrixVector.readVector n final.memory (final.indices 17)) ∧
        D.S=NLARootOldPoleOneColumn.column (NLAIndividualMatrixVector.readVector n final.memory (final.indices 17)) ∧
        D.F=NLARootOldPoleOneColumn.core (final.registers 106165) ∧ D.H=paperH n initial ∧
        ‖D.B-A‖ < initial.registers 90000/3 ∧
        8*NLARootOldPoleReferenceDistance.paperG0 n (initial.registers 90000) ≤ ‖D.B.charpoly.discr‖ := by
  have hn : 2 ≤ initial.indices 0 := by rw [f.dimension];exact f.order
  have hmn' : initial.indices 107700 ≤ initial.indices 0 := by rw [f.dimension];exact hmn
  obtain ⟨rawRadius,heR,hhR,hpcR,hR⟩:=NLARootPaperDyadicRadius.radiusProgram_correct
    initial hp hn f.level_positive hm hmn' f.delta_positive f.delta_half
  have hClockR:=NLARootPaperDyadicRadius.radiusProgram_cover_clock initial hn f.level_positive hm hmn'
    f.delta_positive f.delta_half (by simpa only [f.dimension] using f.cover)
  let radius:MachineState:={rawRadius with pc:=0}
  have fR : SeedFacts n radius A Xold Yold := radius_seed_facts f hR
  have hR0 : NLARootPaperDyadicRadius.Result initial radius := {hR with}
  have hnR : 2 ≤ radius.indices 0 := by rw [fR.dimension];exact fR.order
  obtain ⟨ti,done,heI,hhI,hClockI,hI⟩:=
    NLARootOldPoleInitialRuntimeRoot.initialRuntimeProgram_correct scheme hq radius rfl
      hnR fR.level_positive fR.delta_positive hR0.positive
      (by simpa only [fR.dimension] using fR.x_span)
      (by simpa only [fR.dimension] using fR.y_span)
      (by simpa only [fR.dimension] using fR.b_span)
      (by simpa only [fR.dimension] using fR.nodes_span)
  let tr:=4*NLARootPaperDyadicRadius.halvingCount (NLARootPaperDyadicRadius.threshold initial)+16
  let ticks:=tr+1+(ti+1+0)
  have hReset : {initial with pc:=0}=initial := by rw [←hp]
  have heR0 : execute NLARootPaperDyadicRadius.radiusProgram tr {initial with pc:=0}=some rawRadius := by
    simpa only [hReset] using heR
  have hTrace : ChainExecution (sources scheme) initial ticks done :=
    .cons _ _ initial rawRadius done tr (ti+1+0) heR0 hhR
      (.cons _ [] rawRadius done done ti 0 heI hhI (.nil done))
  have he:=NLARootChargedChainEndpoint.chain_executes (sources scheme) (size scheme)
    (by simp [sources]) initial done ticks hp hTrace
  let final:MachineState:={done with pc:=size scheme}
  have hIFinal : NLARootOldPoleInitialRuntime.Result q R radius final :=
    NLARootOldPoleInitialRuntimeRoot.result_pc_transfer hI (size scheme)
  refine ⟨ticks,final,radius,he,program_halted scheme final rfl,?_,rfl,hR0,fR,hIFinal,?_⟩
  · rw [fR.dimension] at hClockI
    dsimp only [ticks,tr]
    omega
  · obtain ⟨D,hB,hX,hY,hNodes,hQ,hS,hF,hH,hGammaR,hGammaL,hError,hDiscr⟩:=
      NLARootOldPolePhysicalSource.runtime_source_data A Xold Yold fR hR0 hIFinal
    refine ⟨D,hB,hX,hY,hNodes,hQ,hS,hF,?_,?_,?_⟩
    · rw [hH]
      unfold paperH
      rw [hR0.indices 91010 (by decide) (by decide)]
    · rw [hR0.reals 90000 (by decide)] at hError
      exact hError
    · rw [hR0.reals 90000 (by decide)] at hDiscr
      exact hDiscr

end NLARootOldPoleRadiusRuntime
end
