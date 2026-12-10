module

public import SpectralRegularisation.Implementation.FastWeightedPhaseMachineWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFastWeightedPhaseExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastWeightedPhaseProgram
open NLAFastWeightedPhaseMachine NLAPhaseRadialCircleExecution

theorem phaseProgram_correct (k K N Q m M gs ps qs nodes B : ℕ) (hk : 2 ≤ k)
    (g p q : Polynomial ℂ) (points : ℕ → ℂ) (c0 : ℂ) (r D : ℝ)
    (hg : g.natDegree<K) (hpDegree : p.degree<(N:WithBot ℕ)) (hqDegree : q.degree<(Q:WithBot ℕ))
    (hGBefore : gs+2*K ≤ B) (hPBefore : ps+2*N ≤ B) (hQBefore : qs+2*Q ≤ B)
    (hNodesBefore : nodes+2*m ≤ B) (hD : 1 ≤ D) (hSpacing : 2*(M:ℝ) ≤ D) (hCount : m ≤ M)
    (s : MachineState) (hp : s.pc=0) (hK : s.indices 40300=K) (hGS : s.indices 40301=gs)
    (hB : s.indices 40302=B) (hN : s.indices 40400=N) (hQ : s.indices 40401=Q)
    (hm : s.indices 40402=m) (hM : s.indices 40403=M) (hPS : s.indices 40404=ps)
    (hQS : s.indices 40405=qs) (hNodes : s.indices 40406=nodes)
    (hRadius : s.registers 43=r) (hDWord : s.registers 44=D)
    (hInput : NLAExponentialWeightCoefficientProgram.coefficientInput s=c0)
    (hGWords : ∀ i<K,NLAPolynomialDegree.readComplex s.memory gs i=g.coeff i)
    (hPWords : ∀ i<N,NLAPolynomialDegree.readComplex s.memory ps i=p.coeff i)
    (hQWords : ∀ i<Q,NLAPolynomialDegree.readComplex s.memory qs i=q.coeff i)
    (hNodeWords : ∀ i<m,NLAPolynomialDegree.readComplex s.memory nodes i=points i) :
    ∃ A exponent ticks f j z0,A=2^exponent ∧
      execute (phaseProgram k) ticks s=some f ∧ Halted (phaseProgram k) f ∧
      ticks ≤ wholeClock k K A N Q m M ∧ f.indices 1=j ∧ j ≤ M ∧
      z0=(⟨f.registers 46,f.registers 47⟩:ℂ) ∧ ‖z0‖=1 ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=(r:ℂ)*NLAPhaseTrialResult.trialValue z0 D j ∧
      (49/50:ℝ)*sSup ((fun z : ℂ=>‖(radialPolynomial r g*
        NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)).eval z‖) '' Metric.sphere 0 1) ≤
          ‖(radialPolynomial r g*NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)).eval z0‖ ∧
      (∀ i<m,‖p.eval (points i)‖/(10*D) ≤
        ‖p.eval (points i)-(⟨f.registers 4,f.registers 5⟩:ℂ)*q.eval (points i)‖) ∧
      1 ≤ A ∧ NLADyadicWeightBudget.coordinateBudget c0 ≤ (A:ℝ) ∧
      (A:ℝ) ≤ 2*NLADyadicWeightBudget.coordinateBudget c0 ∧
      (∀ x : ℕ,x<B ∨ wholeEnd k K A N Q m M B ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,40500 ≤ i → f.indices i=s.indices i) ∧
      (∀ v : ℕ,51 ≤ v → f.registers v=s.registers v) := by
  let u0:=frontState k s
  have he0 : execute (phaseProgram k) 1 s=some u0 := front_execute k s hp
  have hInput0 : NLAExponentialWeightCoefficientProgram.coefficientInput u0=c0 := by
    simpa [u0,frontState,NLAExponentialWeightCoefficientProgram.coefficientInput] using hInput
  obtain ⟨A,e,tr,rr,j0,hA,heR,hhR,htR,hj0,hjR,hFront,hzR,hnormR,hnear,hPos,hLow,hUp,hmR,hiR,hrR⟩:=
    NLAPhaseRadialCircleExecution.radialCircleProgram_correct k K gs B hk g c0 r hg hGBefore
      {u0 with pc:=0} rfl hK hGS hB (by simpa [u0,frontState] using hRadius) hInput0 hGWords
  have hstartR : relocateState (beforeBlocks k 1).length {u0 with pc:=0}=u0 := by
    simp [u0,frontState,relocateState,beforeBlocks_length k 1 (by decide),address,blockLengths]
  have he1:=embedProgram_execute (beforeBlocks k 1) (NLAPhaseRadialCircleProgram.radialCircleProgram k)
    (afterBlocks k 1) (radialReturn k) tr {u0 with pc:=0} rr heR
  rw [hstartR,←as_radial_embed] at he1
  have hsR:=embedProgram_halt_target (beforeBlocks k 1) (NLAPhaseRadialCircleProgram.radialCircleProgram k)
    (afterBlocks k 1) (radialReturn k) rr hhR
  rw [←as_radial_embed] at hsR
  let u1:=relocateState (beforeBlocks k 1).length rr
  let u2:=radialJump k u1
  have he2 : execute (phaseProgram k) 1 u1=some u2 := radialReturn_execute k u1 hsR
  let u3:=pointReady k u2
  have he3 : execute (phaseProgram k) 5 u2=some u3 := point_execute k u2 rfl
  let u4:=evaluationReady k u3
  have he4 : execute (phaseProgram k) 10 u3=some u4 := evaluation_execute k u3 rfl
  let E:=NLAPhaseWeightLayout.workspaceEnd k K A (B+2*K)
  let z0 : ℂ:=⟨rr.registers 4,rr.registers 5⟩
  have hE : B ≤ E := by
    dsimp [E,NLAPhaseWeightLayout.workspaceEnd,NLAPhaseWeightLayout.scratchBase,
      NLAPhaseWeightLayout.productBase,NLAPhaseWeightLayout.taylorPad,NLAPhaseWeightLayout.gPad]
    omega
  have hInputs3 (i : ℕ) (hi : 40400 ≤ i) : u3.indices i=s.indices i := by
    simpa [u3,pointReady,u2,radialJump,u1,relocateState,u0,frontState] using hiR i hi
  have hFront3 : u3.indices 40101=E := hFront
  have hI4 : NLAPhaseTwinEvaluationMetadata.Inputs N Q m ps qs nodes E M u4 :=
    evaluation_inputs k N Q m M ps qs nodes E u3
      ((hInputs3 40400 (by decide)).trans hN) ((hInputs3 40401 (by decide)).trans hQ)
      ((hInputs3 40402 (by decide)).trans hm) ((hInputs3 40403 (by decide)).trans hM)
      ((hInputs3 40404 (by decide)).trans hPS) ((hInputs3 40405 (by decide)).trans hQS)
      ((hInputs3 40406 (by decide)).trans hNodes) hFront3
  have hMem4 : u4.memory=rr.memory := by
    simp [u4,evaluationReady,run_memory,u3,pointReady,u2,radialJump,u1,relocateState]
  have hLow4 : ∀ x : ℕ,x<B → u4.memory x=s.memory x := by
    intro x hx;rw [hMem4];exact hmR x (Or.inl hx)
  have hP4 : ∀ i<N,NLAPolynomialDegree.readComplex u4.memory ps i=p.coeff i := by
    intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory u4.memory ps N B hLow4 hPBefore i hi).trans (hPWords i hi)
  have hQ4 : ∀ i<Q,NLAPolynomialDegree.readComplex u4.memory qs i=q.coeff i := by
    intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory u4.memory qs Q B hLow4 hQBefore i hi).trans (hQWords i hi)
  have hNodes4 : ∀ i<m,NLAPolynomialDegree.readComplex u4.memory nodes i=points i := by
    intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory u4.memory nodes m B hLow4 hNodesBefore i hi).trans (hNodeWords i hi)
  have hR50 : rr.registers 50=r := by
    rw [hrR 50 (by decide)]
    simpa [u0,frontState] using hRadius
  have hD44 : rr.registers 44=D := by
    rw [hrR 44 (by decide)]
    simpa [u0,frontState] using hDWord
  have hD4 : u4.registers 44=D := by
    simpa [u4,evaluationReady,run_reals,u3,pointReady,u2,radialJump,u1,relocateState] using hD44
  have hR4 : u4.registers 43=r := by
    simpa [u4,evaluationReady,run_reals,u3,pointReady,u2,radialJump,u1,relocateState] using hR50
  have hz4R : u4.registers 41=z0.re := by simp [u4,evaluationReady,run_reals,u3,pointReady,u2,radialJump,u1,relocateState,z0]
  have hz4I : u4.registers 42=z0.im := by simp [u4,evaluationReady,run_reals,u3,pointReady,u2,radialJump,u1,relocateState,z0]
  obtain ⟨tt,v,j,heT,hhT,hpcT,htT,hj,hjM,hzT,hpasses,hmT,hiT,hrT⟩:=
    NLAPhaseTwinEvaluationExecution.twinProgram_correct k N Q m M ps qs nodes E hk p q points hpDegree hqDegree
      (hPBefore.trans hE) (hQBefore.trans hE) (hNodesBefore.trans hE) D r z0 hD hSpacing hCount
      {u4 with pc:=0} rfl (NLAPhaseTwinEvaluationMetadata.inputs_at_pc hI4 0) hD4 hz4R hz4I hR4 hP4 hQ4 hNodes4
  have hstartT : relocateState (beforeBlocks k 4).length {u4 with pc:=0}=u4 := by
    simp [u4,evaluationReady,relocateState,beforeBlocks_length k 4 (by decide)]
  have he5:=embedProgram_execute (beforeBlocks k 4) (NLAPhaseTwinEvaluationProgram.twinProgram k)
    (afterBlocks k 4) (twinReturn k) tt {u4 with pc:=0} v heT
  rw [hstartT,←as_twin_embed] at he5
  have hsT:=embedProgram_halt_target (beforeBlocks k 4) (NLAPhaseTwinEvaluationProgram.twinProgram k)
    (afterBlocks k 4) (twinReturn k) v hhT
  rw [←as_twin_embed] at hsT
  let u5:=relocateState (beforeBlocks k 4).length v
  obtain ⟨he6,hh6⟩:=output_execute k u5 hsT
  let final:=outputState k u5
  have hV50 : u5.registers 50=r := by
    change v.registers 50=r
    rw [hrT 50 (by decide)]
    simpa [u4,evaluationReady,run_reals,u3,pointReady,u2,radialJump,u1,relocateState] using hR50
  have hPhysical : (⟨final.registers 4,final.registers 5⟩:ℂ)=
      (r:ℂ)*(⟨v.registers 4,v.registers 5⟩:ℂ) := by
    rw [show (⟨final.registers 4,final.registers 5⟩:ℂ)=
      (u5.registers 50:ℂ)*(⟨u5.registers 4,u5.registers 5⟩:ℂ) from output_value k u5,hV50]
    rfl
  have hSaved : z0=(⟨final.registers 46,final.registers 47⟩:ℂ) := by
    apply Complex.ext <;>
      simp [final,outputState,u5,relocateState,hrT 46 (by decide),hrT 47 (by decide),
        u4,evaluationReady,run_reals,u3,pointReady,u2,radialJump,u1,z0]
  refine ⟨A,e,1+tr+1+5+10+tt+2,final,j,z0,hA,?_,hh6,?_,hj,hjM,hSaved,hnormR,
    hPhysical.trans (congrArg ((r:ℂ)*·) hzT),hnear,?_,hPos,hLow,hUp,?_,?_,?_⟩
  · rw [execute_add,execute_add,execute_add,execute_add,execute_add,execute_add,
      he0,Option.bind_some,he1,Option.bind_some,he2,Option.bind_some,he3,Option.bind_some,
      he4,Option.bind_some,he5,Option.bind_some];exact he6
  · unfold wholeClock;omega
  · intro i hi;rw [hPhysical];exact hpasses i hi
  · intro x hx
    have hRout : x<B ∨ NLAPhaseRadialCircleProgram.wholeEnd k K A B ≤ x := by
      rcases hx with h|h;exact Or.inl h;exact Or.inr ((le_max_left _ _).trans h)
    have hTout : x<E ∨ NLAPhaseTwinEvaluationExecution.finalEnd k N Q m M E ≤ x := by
      rcases hx with h|h;exact Or.inl (by omega);exact Or.inr ((le_max_right _ _).trans h)
    exact (hmT x hTout).trans ((congrFun hMem4 x).trans (hmR x hRout))
  · intro i hi
    change v.indices i=s.indices i
    rw [hiT i (by omega),evaluation_high k i u3 hi]
    exact hInputs3 i (by omega)
  · intro a ha
    change (Function.update (Function.update u5.registers 4 (u5.registers 50*u5.registers 4))
      5 (u5.registers 50*u5.registers 5)) a=s.registers a
    rw [Function.update_of_ne (by omega : a≠5),Function.update_of_ne (by omega : a≠4)]
    change v.registers a=s.registers a
    rw [hrT a (by omega)]
    simp only [u4,evaluationReady,run_reals,u3,pointReady,u2,radialJump,u1,relocateState,
      Function.update_of_ne (by omega : a≠43),Function.update_of_ne (by omega : a≠42),
      Function.update_of_ne (by omega : a≠41),Function.update_of_ne (by omega : a≠47),Function.update_of_ne (by omega : a≠46)]
    rw [hrR a (by omega)]
    simp [u0,frontState,Function.update_of_ne (by omega : a≠50)]

end NLAFastWeightedPhaseExecution
