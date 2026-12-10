module

public import SpectralRegularisation.Implementation.RootInitialPhasePolicyWork
public import SpectralRegularisation.Implementation.RootPhaseParametersExecutionWork
public import SpectralRegularisation.Implementation.RootOldPoleRadiusRuntimeWork
public import SpectralRegularisation.Implementation.RootOldPoleRootGeometryWork

@[expose] public section

/-! Actual initial policy, exact phase parameters, radius and structured
initializer. Only preceding executed-seed facts are inputs. Small n use
terminal m1 through an actual branch. No m, radius, source certificate,
root family, future trace or clock bound is supplied to the machine. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialReferenceController
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootOldPoleSeedFacts NLARootInitialPhasePolicy NLARootPhaseParameters
open scoped Matrix.Norms.L2Operator

def SourceWords (n : ℕ) (s : MachineState) (D : NLAResolventTrueVectors.SourceData n 1 1) : Prop :=
  D.B=NLAMatrixMemoryRefinement.readMatrix s.memory (s.indices 21) n ∧
  D.X₀=NLAMatrixMemoryRefinement.readMatrix s.memory (s.indices 19) n ∧
  D.W₀=NLAMatrixMemoryRefinement.readMatrix s.memory (s.indices 20) n ∧
  D.eigenvals=NLAIndividualMatrixVector.readVector n s.memory (s.indices 15) ∧
  D.Q=NLARootOldPoleOneColumn.column (NLAIndividualMatrixVector.readVector n s.memory (s.indices 17)) ∧
  D.S=NLARootOldPoleOneColumn.column (NLAIndividualMatrixVector.readVector n s.memory (s.indices 17)) ∧
  D.F=NLAFFTClientReferenceCauchyPencilCharpolyValues.smallMatrix 1 (s.indices 16) s.memory ∧
  D.F=NLARootOldPoleOneColumn.core (s.registers 106165) ∧ D.H=paperH n s ∧
  (∀ i j : Fin n,i≠j → s.registers 90000/(8*(n:ℝ)) ≤ ‖D.eigenvals i-D.eigenvals j‖)

def History (n q R : ℕ) (initial final : MachineState) (A Xold Yold : CMatrix n) : Prop :=
  ∃ radiusInitial radius : MachineState,
    NLARootPaperDyadicRadius.Result radiusInitial radius ∧
    SeedFacts n radius A Xold Yold ∧
    NLARootOldPoleInitialRuntime.Result q R radius final ∧
    radius.registers 90000=initial.registers 90000 ∧
    radius.indices 91010=initial.indices 91010 ∧
    radius.indices 107700=phaseM n (initialDepth n) ∧ radius.indices 107710=phaseK n

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [policyProgram,NLARootPhaseParametersProgram.phaseProgram,NLARootOldPoleRadiusRuntime.program scheme]

def size {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : ℕ :=
  ((sources scheme).map List.length).sum

def controllerProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (size scheme)++[.halt]

theorem program_halted {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (s : MachineState) (hp : s.pc=size scheme) : Halted (controllerProgram scheme) s := by
  have h:=instruction_at_prefix (chainCode (sources scheme) 0 (size scheme)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,controllerProgram,hp,size] using h

theorem phase_seed_facts {n : ℕ} {initial final : MachineState} {A Xold Yold : CMatrix n}
    (f : SeedFacts n initial A Xold Yold) (h : Result initial final) :
    SeedFacts n {final with pc:=0} A Xold Yold := by
  apply SeedFacts.transfer (new:={final with pc:=0}) f h.memory _ (congrFun h.reals 90000)
  intro i hi
  have hSmall : i<107700 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  exact h.indices i (by omega) (by omega) (Or.inl (by omega))

theorem program_correct {n q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (initial : MachineState) (hp : initial.pc=0) (A Xold Yold : CMatrix n)
    (f : SeedFacts n initial A Xold Yold) :
    ∃ ticks final,execute (controllerProgram scheme) ticks initial=some final ∧
      Halted (controllerProgram scheme) final ∧
      NLALocalIterationRootGeometry.Geometry final ∧
      ticks ≤ (NLARootOldPoleOuterProduct.coefficient q R+3000)*(n+1)^2+
        10000*(n+1)+200*(initial.indices 91010+1)+8 ∧
      final.indices 0=n ∧ final.indices 1=1 ∧ final.indices 91010=initial.indices 91010 ∧
      final.registers 90000=initial.registers 90000 ∧
      final.indices 107800=initialDepth n ∧
      final.indices 107700=phaseM n (initialDepth n) ∧ final.indices 107710=phaseK n ∧
      ∃ D : NLAResolventTrueVectors.SourceData n 1 1,SourceWords n final D ∧
        ‖D.B-A‖ < initial.registers 90000/3 ∧
        8*NLARootOldPoleReferenceDistance.paperG0 n (initial.registers 90000) ≤ ‖D.B.charpoly.discr‖ := by
  have hBefore0 : ({policyState initial with pc:=0}:MachineState).indices 0=initial.indices 0 :=
    index_frame initial 0 (by decide) (by decide)
  have hBeforeN : (policyState initial).indices 0=n :=
    (index_frame initial 0 (by decide) (by decide)).trans f.dimension
  have hBeforeL : ({policyState initial with pc:=0}:MachineState).indices 91010=initial.indices 91010 :=
    index_frame initial 91010 (by decide) (by decide)
  have hBeforeDepth : ({policyState initial with pc:=0}:MachineState).indices 107800=
      initialDepth (initial.indices 0) := by simp [policyState]
  obtain ⟨heD,hhD,hDepth,hMem,hReal⟩:=policy_correct {initial with pc:=0} rfl
  have fD := NLARootInitialPhasePolicy.seed_facts f
  have hnD : 2 ≤ ({policyState initial with pc:=0}:MachineState).indices 0 := by
    rw [hBefore0,f.dimension];exact f.order
  obtain ⟨tp,phaseRaw,heP,hhP,hClockP,hP⟩:=
    phaseProgram_correct {policyState initial with pc:=0} rfl hnD
  let phaseInput:MachineState:={phaseRaw with pc:=0}
  have fP : SeedFacts n phaseInput A Xold Yold := phase_seed_facts fD hP
  have hPL : phaseInput.indices 91010=initial.indices 91010 :=
    (hP.indices 91010 (by decide) (by decide) (Or.inl (by decide))).trans hBeforeL
  have hPD : phaseInput.registers 90000=initial.registers 90000 := congrFun hP.reals 90000
  have hDepthP : phaseInput.indices 107800=initialDepth n := by
    change phaseRaw.indices 107800=_
    rw [hP.depth,hBeforeDepth,f.dimension]
  have hMP : phaseInput.indices 107700=phaseM n (initialDepth n) := by
    change phaseRaw.indices 107700=_
    rw [hP.m_value,hBefore0,hBeforeDepth,f.dimension]
  have hKP : phaseInput.indices 107710=phaseK n := by
    change phaseRaw.indices 107710=_
    rw [hP.k_value,hBefore0,f.dimension]
  obtain ⟨tr,rawEnd,radius,heR,hhR,hClockR,hRpc,hRadius,fRadius,hIR,
    D,hB,hX,hY,hNodes,hQ,hS,hF,hH,hError,hDiscr⟩:=
    NLARootOldPoleRadiusRuntime.program_correct scheme hq phaseInput rfl A Xold Yold fP
      hP.m_positive (by change phaseRaw.indices 107700 ≤ n; rw [←hBeforeN]; exact hP.m_upper)
  have hHigh (i : ℕ) (hi : i∈[91010,107700,107710,107800]) :
      rawEnd.indices i=phaseInput.indices i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;>
      exact (hIR.high_indices _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (hRadius.indices _ (by decide) (by decide))
  have hEndD : rawEnd.registers 90000=initial.registers 90000 :=
    ((hIR.reals 90000 (by decide) (by decide)).trans (hRadius.reals 90000 (by decide))).trans hPD
  have hEndL : rawEnd.indices 91010=initial.indices 91010 := (hHigh 91010 (by decide)).trans hPL
  have hFPhysical : D.F=NLAFFTClientReferenceCauchyPencilCharpolyValues.smallMatrix 1
      (rawEnd.indices 16) rawEnd.memory := by
    rw [hF]
    ext i j
    have hi : i.val=0 := by omega
    have hj : j.val=0 := by omega
    change (rawEnd.registers 106165:ℂ)=NLAPolynomialDegree.readComplex rawEnd.memory
      (rawEnd.indices 16) (i.val*1+j.val)
    simpa only [hi,hj,zero_mul,zero_add] using hIR.core_words.symm
  have hOldNodes : D.eigenvals=nodes n radius := by
    rw [hNodes]
    funext i
    have hi : i.val<radius.indices 0 := by rw [fRadius.dimension]; exact i.isLt
    exact NLARootOldPoleInitialRuntimeOutputViews.node_words hIR
      (by simpa only [fRadius.dimension] using fRadius.nodes_span) ⟨i.val,hi⟩
  have hRefGap : ∀ i j : Fin n,i≠j →
      rawEnd.registers 90000/(8*(n:ℝ)) ≤ ‖D.eigenvals i-D.eigenvals j‖ := by
    intro i j hij
    rw [hOldNodes,hIR.reals 90000 (by decide) (by decide)]
    exact fRadius.node_gap i j hij
  let ticks:=3+1+(tp+1+(tr+1+0))
  have hTrace : ChainExecution (sources scheme) initial ticks rawEnd :=
    .cons _ _ initial (policyState initial) rawEnd 3 (tp+1+(tr+1+0)) heD hhD
      (.cons _ _ (policyState initial) phaseRaw rawEnd tp (tr+1+0) heP hhP
        (.cons _ [] phaseRaw rawEnd rawEnd tr 0 heR hhR (.nil rawEnd)))
  have he:=NLARootChargedChainEndpoint.chain_executes (sources scheme) (size scheme)
    (by simp [sources]) initial rawEnd ticks hp hTrace
  let final:MachineState:={rawEnd with pc:=size scheme}
  refine ⟨ticks,final,he,program_halted scheme final rfl,?_,?_,?_,hIR.width,hEndL,hEndD,
    (hHigh 107800 (by decide)).trans hDepthP,(hHigh 107700 (by decide)).trans hMP,
    (hHigh 107710 (by decide)).trans hKP,D,?_,?_,?_⟩
  · exact NLARootOldPoleRootGeometry.runtime_geometry A Xold Yold fRadius hRadius
      (NLARootOldPoleInitialRuntimeRoot.result_pc_transfer hIR (size scheme))
  · have hClockP' : tp ≤ 10000*(n+1) := by rw [←hBeforeN]; exact hClockP
    rw [hPL] at hClockR
    dsimp only [ticks]
    omega
  · exact hIR.dimension.trans fRadius.dimension
  · refine ⟨hB,hX,hY,hNodes,hQ,hS,hFPhysical,hF,?_,hRefGap⟩
    rw [hH]
    unfold paperH
    change (2:ℝ)^((256*n*phaseInput.indices 91010)^8)=
      (2:ℝ)^((256*n*rawEnd.indices 91010)^8)
    rw [hPL,hEndL]
  · rw [hPD] at hError;exact hError
  · rw [hPD] at hDiscr;exact hDiscr

/- Attributed composition replay retaining the actual stage witnesses.
The previous endpoint and program are unchanged; zero repeated math credit. -/
theorem program_correct_with_history {n q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (initial : MachineState) (hp : initial.pc=0) (A Xold Yold : CMatrix n)
    (f : SeedFacts n initial A Xold Yold) :
    ∃ ticks final,execute (controllerProgram scheme) ticks initial=some final ∧
      Halted (controllerProgram scheme) final ∧
      NLALocalIterationRootGeometry.Geometry final ∧
      ticks ≤ (NLARootOldPoleOuterProduct.coefficient q R+3000)*(n+1)^2+
        10000*(n+1)+200*(initial.indices 91010+1)+8 ∧
      final.indices 0=n ∧ final.indices 1=1 ∧ final.indices 91010=initial.indices 91010 ∧
      final.registers 90000=initial.registers 90000 ∧
      final.indices 107800=initialDepth n ∧
      final.indices 107700=phaseM n (initialDepth n) ∧ final.indices 107710=phaseK n ∧
      History n q R initial final A Xold Yold ∧
      ∃ D : NLAResolventTrueVectors.SourceData n 1 1,SourceWords n final D ∧
        ‖D.B-A‖ < initial.registers 90000/3 ∧
        8*NLARootOldPoleReferenceDistance.paperG0 n (initial.registers 90000) ≤ ‖D.B.charpoly.discr‖ := by
  have hBefore0 : ({policyState initial with pc:=0}:MachineState).indices 0=initial.indices 0 :=
    index_frame initial 0 (by decide) (by decide)
  have hBeforeN : (policyState initial).indices 0=n :=
    (index_frame initial 0 (by decide) (by decide)).trans f.dimension
  have hBeforeL : ({policyState initial with pc:=0}:MachineState).indices 91010=initial.indices 91010 :=
    index_frame initial 91010 (by decide) (by decide)
  have hBeforeDepth : ({policyState initial with pc:=0}:MachineState).indices 107800=
      initialDepth (initial.indices 0) := by simp [policyState]
  obtain ⟨heD,hhD,hDepth,hMem,hReal⟩:=policy_correct {initial with pc:=0} rfl
  have fD := NLARootInitialPhasePolicy.seed_facts f
  have hnD : 2 ≤ ({policyState initial with pc:=0}:MachineState).indices 0 := by
    rw [hBefore0,f.dimension];exact f.order
  obtain ⟨tp,phaseRaw,heP,hhP,hClockP,hP⟩:=
    phaseProgram_correct {policyState initial with pc:=0} rfl hnD
  let phaseInput:MachineState:={phaseRaw with pc:=0}
  have fP : SeedFacts n phaseInput A Xold Yold := phase_seed_facts fD hP
  have hPL : phaseInput.indices 91010=initial.indices 91010 :=
    (hP.indices 91010 (by decide) (by decide) (Or.inl (by decide))).trans hBeforeL
  have hPD : phaseInput.registers 90000=initial.registers 90000 := congrFun hP.reals 90000
  have hDepthP : phaseInput.indices 107800=initialDepth n := by
    change phaseRaw.indices 107800=_
    rw [hP.depth,hBeforeDepth,f.dimension]
  have hMP : phaseInput.indices 107700=phaseM n (initialDepth n) := by
    change phaseRaw.indices 107700=_
    rw [hP.m_value,hBefore0,hBeforeDepth,f.dimension]
  have hKP : phaseInput.indices 107710=phaseK n := by
    change phaseRaw.indices 107710=_
    rw [hP.k_value,hBefore0,f.dimension]
  obtain ⟨tr,rawEnd,radius,heR,hhR,hClockR,hRpc,hRadius,fRadius,hIR,
    D,hB,hX,hY,hNodes,hQ,hS,hF,hH,hError,hDiscr⟩:=
    NLARootOldPoleRadiusRuntime.program_correct scheme hq phaseInput rfl A Xold Yold fP
      hP.m_positive (by change phaseRaw.indices 107700 ≤ n; rw [←hBeforeN]; exact hP.m_upper)
  have hHigh (i : ℕ) (hi : i∈[91010,107700,107710,107800]) :
      rawEnd.indices i=phaseInput.indices i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;>
      exact (hIR.high_indices _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (hRadius.indices _ (by decide) (by decide))
  have hEndD : rawEnd.registers 90000=initial.registers 90000 :=
    ((hIR.reals 90000 (by decide) (by decide)).trans (hRadius.reals 90000 (by decide))).trans hPD
  have hEndL : rawEnd.indices 91010=initial.indices 91010 := (hHigh 91010 (by decide)).trans hPL
  have hFPhysical : D.F=NLAFFTClientReferenceCauchyPencilCharpolyValues.smallMatrix 1
      (rawEnd.indices 16) rawEnd.memory := by
    rw [hF]
    ext i j
    have hi : i.val=0 := by omega
    have hj : j.val=0 := by omega
    change (rawEnd.registers 106165:ℂ)=NLAPolynomialDegree.readComplex rawEnd.memory
      (rawEnd.indices 16) (i.val*1+j.val)
    simpa only [hi,hj,zero_mul,zero_add] using hIR.core_words.symm
  have hOldNodes : D.eigenvals=nodes n radius := by
    rw [hNodes]
    funext i
    have hi : i.val<radius.indices 0 := by rw [fRadius.dimension]; exact i.isLt
    exact NLARootOldPoleInitialRuntimeOutputViews.node_words hIR
      (by simpa only [fRadius.dimension] using fRadius.nodes_span) ⟨i.val,hi⟩
  have hRefGap : ∀ i j : Fin n,i≠j →
      rawEnd.registers 90000/(8*(n:ℝ)) ≤ ‖D.eigenvals i-D.eigenvals j‖ := by
    intro i j hij
    rw [hOldNodes,hIR.reals 90000 (by decide) (by decide)]
    exact fRadius.node_gap i j hij
  let ticks:=3+1+(tp+1+(tr+1+0))
  have hTrace : ChainExecution (sources scheme) initial ticks rawEnd :=
    .cons _ _ initial (policyState initial) rawEnd 3 (tp+1+(tr+1+0)) heD hhD
      (.cons _ _ (policyState initial) phaseRaw rawEnd tp (tr+1+0) heP hhP
        (.cons _ [] phaseRaw rawEnd rawEnd tr 0 heR hhR (.nil rawEnd)))
  have he:=NLARootChargedChainEndpoint.chain_executes (sources scheme) (size scheme)
    (by simp [sources]) initial rawEnd ticks hp hTrace
  let final:MachineState:={rawEnd with pc:=size scheme}
  have hHistory : History n q R initial final A Xold Yold :=
    ⟨phaseInput,radius,hRadius,fRadius,
      NLARootOldPoleInitialRuntimeRoot.result_pc_transfer hIR (size scheme),
      (hRadius.reals 90000 (by decide)).trans hPD,
      (hRadius.indices 91010 (by decide) (by decide)).trans hPL,
      (hRadius.indices 107700 (by decide) (by decide)).trans hMP,
      (hRadius.indices 107710 (by decide) (by decide)).trans hKP⟩
  refine ⟨ticks,final,he,program_halted scheme final rfl,?_,?_,?_,hIR.width,hEndL,hEndD,
    (hHigh 107800 (by decide)).trans hDepthP,(hHigh 107700 (by decide)).trans hMP,
    (hHigh 107710 (by decide)).trans hKP,hHistory,D,?_,?_,?_⟩
  · exact NLARootOldPoleRootGeometry.runtime_geometry A Xold Yold fRadius hRadius
      (NLARootOldPoleInitialRuntimeRoot.result_pc_transfer hIR (size scheme))
  · have hClockP' : tp ≤ 10000*(n+1) := by rw [←hBeforeN]; exact hClockP
    rw [hPL] at hClockR
    dsimp only [ticks]
    omega
  · exact hIR.dimension.trans fRadius.dimension
  · refine ⟨hB,hX,hY,hNodes,hQ,hS,hFPhysical,hF,?_,hRefGap⟩
    rw [hH]
    unfold paperH
    change (2:ℝ)^((256*n*phaseInput.indices 91010)^8)=
      (2:ℝ)^((256*n*rawEnd.indices 91010)^8)
    rw [hPL,hEndL]
  · rw [hPD] at hError;exact hError
  · rw [hPD] at hDiscr;exact hDiscr

end NLARootInitialReferenceController
end
