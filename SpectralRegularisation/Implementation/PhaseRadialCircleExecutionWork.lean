module

public import SpectralRegularisation.Implementation.PhaseRadialCircleSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseRadialCircleExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPhaseRadialCircleProgram
open NLAPhaseRadialCircleSetup

def radialPolynomial (r : ℝ) (g : Polynomial ℂ) : Polynomial ℂ :=
  NLAGeometricCoefficientScalePolynomial.scaledPolynomial 1 r g

theorem radialPolynomial_eq (r : ℝ) (g : Polynomial ℂ) :
    radialPolynomial r g=g.comp (Polynomial.C (r:ℂ)*Polynomial.X) := by
  simp [radialPolynomial,NLAGeometricCoefficientScalePolynomial.scaledPolynomial]

theorem radialCircleProgram_correct (k K source B : ℕ) (hk : 2 ≤ k)
    (g : Polynomial ℂ) (c0 : ℂ) (r : ℝ) (hg : g.natDegree<K) (hBefore : source+2*K ≤ B)
    (s : MachineState) (hp : s.pc=0) (hK : s.indices 40300=K)
    (hS : s.indices 40301=source) (hB : s.indices 40302=B)
    (hr : s.registers 43=r) (hInput : NLAExponentialWeightCoefficientProgram.coefficientInput s=c0)
    (hWords : ∀ i<K,NLAPolynomialDegree.readComplex s.memory source i=g.coeff i) :
    ∃ A exponent ticks f j,A=2^exponent ∧
      execute (radialCircleProgram k) ticks s=some f ∧ Halted (radialCircleProgram k) f ∧
      ticks ≤ wholeClock k K A ∧
      j<NLAPhaseMultipointProgram.sampleCount (NLAPhaseWeightLayout.outputCount K A) ∧ f.indices 1=j ∧
      f.indices 40101=NLAPhaseWeightLayout.workspaceEnd k K A (B+2*K) ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=NLACayleyGridMachine.flatSample
        (NLAPhaseMultipointProgram.mesh (NLAPhaseWeightLayout.outputCount K A)) 1 j ∧
      ‖(⟨f.registers 4,f.registers 5⟩:ℂ)‖=1 ∧
      (49/50:ℝ)*sSup ((fun z : ℂ=>‖(radialPolynomial r g*
        NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)).eval z‖) '' Metric.sphere 0 1) ≤
          ‖(radialPolynomial r g*NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)).eval
            (⟨f.registers 4,f.registers 5⟩:ℂ)‖ ∧
      1 ≤ A ∧ NLADyadicWeightBudget.coordinateBudget c0 ≤ (A:ℝ) ∧
      (A:ℝ) ≤ 2*NLADyadicWeightBudget.coordinateBudget c0 ∧
      (∀ x : ℕ,x<B ∨ wholeEnd k K A B ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,40400 ≤ i → f.indices i=s.indices i) ∧
      (∀ v : ℕ,44 ≤ v → f.registers v=s.registers v) := by
  have hDegree : g.degree<(K:WithBot ℕ) := Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hg)
  let u0:=prepared k 1 copyAssignments s
  have he0 : execute (radialCircleProgram k) 7 s=some u0 :=
    assignments_execute k 0 1 copyAssignments (by decide) rfl s (by simpa [address,blockLengths] using hp)
  obtain ⟨hc0,hN0,hM0,hSource0,hB0⟩:=copy_values k K source B s hK hS hB
  have hm0 : u0.memory=s.memory := prepared_memory k 1 _ s
  have hRe0 : u0.registers=s.registers := prepared_reals k 1 _ s
  obtain ⟨tc,c,heC,hhC,hpcC,hCopy,htC⟩:=NLAPolynomialPadCopy.padCopyProgram_correct K K source B g le_rfl
    (Or.inr (Or.inr hBefore)) {u0 with pc:=0} rfl hN0 hM0 hSource0 hB0
      (by simpa only [hm0] using hWords)
  let u2:=callResult k 2 c
  have he1 : execute (radialCircleProgram k) (tc+1) u0=some u2 :=
    execute_call k 1 2 NLAPolynomialPadCopy.padCopyProgram (by decide) rfl u0 c rfl tc heC hhC
  have hc2 : Cache K source B u2 := by
    apply cache_transfer K source B u0 u2 hc0
    intro i hi
    exact hCopy.indices i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
  let u3:=scaleReady k u2
  have he2 : execute (radialCircleProgram k) 3 u2=some u3 := scaleSetup_execute k u2 rfl
  have hc3 : Cache K source B u3 := scaleReady_cache k K source B u2 hc2
  have hN3 : u3.indices 0=K := by simpa [u3,scaleReady,u2,callResult] using hCopy.count
  have hBase3 : u3.indices 15=B := by simp [u3,scaleReady,hc2.arena,hc2.zero]
  have hAlpha3 : u3.registers 8=1 := by simp [u3,scaleReady]
  have hRho3 : u3.registers 9=r := by
    change u2.registers 43=r
    exact (hCopy.registers 43 (by decide)).trans ((congrFun hRe0 43).trans hr)
  have hPrefReal (v : ℕ) (hv : 10 ≤ v) : u3.registers v=s.registers v := by
    simp only [u3,scaleReady,Function.update_of_ne (by omega : v≠9),
      Function.update_of_ne (by omega : v≠8)]
    exact (hCopy.registers v (by omega)).trans (congrFun hRe0 v)
  have hCWords : ∀ i<K,NLAPolynomialDegree.readComplex u3.memory B i=g.coeff i := by
    intro i hi
    have hw:=hCopy.coefficients i hi
    rw [NLANewtonReciprocal.truncate_eq_self K g hDegree] at hw
    exact hw
  obtain ⟨hScaledDegree,d,heG,hhG,hpcG,hN4,hCounter4,hBase4,hPower4,hGWords,hGMem,hGIdx,hGReal⟩:=
    NLAGeometricCoefficientScalePolynomial.scaleProgram_polynomial_correct K B 1 r g hDegree
      {u3 with pc:=0} rfl hN3 hBase3 hAlpha3 hRho3 hCWords
  let u4:=callResult k 4 d
  have he3 : execute (radialCircleProgram k) (11*K+6+1) u3=some u4 :=
    execute_call k 3 4 NLAGeometricCoefficientScaleMachine.scaleProgram (by decide) rfl u3 d rfl (11*K+6) heG hhG
  have hc4 : Cache K source B u4 := by
    apply cache_transfer K source B u3 u4 hc3
    intro i hi
    exact hGIdx i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
  let u5:=prepared k 5 weightAssignments u4
  have he4 : execute (radialCircleProgram k) 5 u4=some u5 :=
    assignments_execute k 4 5 weightAssignments (by decide) rfl u4 rfl
  obtain ⟨hK5,hB5,hFront5⟩:=weight_values k K source B u4 hc4
  have hRe5 (v : ℕ) (hv : 10 ≤ v) : u5.registers v=s.registers v :=
    (congrFun (prepared_reals k 5 weightAssignments u4) v).trans ((hGReal v (by omega)).trans (hPrefReal v hv))
  have hInput5 : NLAExponentialWeightCoefficientProgram.coefficientInput u5=c0 := by
    change (⟨u5.registers 20,u5.registers 21⟩:ℂ)=c0
    rw [hRe5 20 (by decide),hRe5 21 (by decide)];exact hInput
  have hG5 : ∀ i<K,NLAPolynomialDegree.readComplex u5.memory B i=(radialPolynomial r g).coeff i := by
    intro i hi;rw [prepared_memory];exact hGWords i hi
  obtain ⟨A,e,tw,f,j,hA,heW,hhW,hpcW,htW,hj,hfj,hFront,hz,hnorm,hnear,hPos,hLow,hUp,hmW,hiW,hrW⟩:=
    NLAPhaseWeightedCircleExecution.weightedCircleProgram_correct k K B (B+2*K) hk
      (radialPolynomial r g) c0 (natDegree_lt_of_degree_lt K (by omega) _ hScaledDegree) le_rfl
      {u5 with pc:=0} rfl hK5 hB5 hFront5 hInput5 hG5
  have hstart : relocateState (beforeBlocks k 5).length {u5 with pc:=0}=u5 := by
    simp [u5,prepared,callResult,relocateState,beforeBlocks_length k 5 (by decide)]
  have he5:=embedProgram_execute (beforeBlocks k 5) (NLAPhaseWeightedCircleProgram.weightedCircleProgram k)
    [] .halt tw {u5 with pc:=0} f heW
  rw [hstart,←as_circle_embed] at he5
  have hh5:=embedProgram_halt_target (beforeBlocks k 5) (NLAPhaseWeightedCircleProgram.weightedCircleProgram k) [] .halt f hhW
  rw [←as_circle_embed] at hh5
  refine ⟨A,e,7+(tc+1)+3+(11*K+6+1)+5+tw,relocateState (beforeBlocks k 5).length f,j,hA,?_,hh5,
    ?_,hj,hfj,hFront,hz,hnorm,hnear,hPos,hLow,hUp,?_,?_,?_⟩
  · rw [execute_add,execute_add,execute_add,execute_add,execute_add,
      he0,Option.bind_some,he1,Option.bind_some,he2,Option.bind_some,he3,Option.bind_some,
      he4,Option.bind_some];exact he5
  · unfold wholeClock;omega
  · intro x hx
    have hCopyOut : x<B ∨ B+2*K ≤ x := by
      rcases hx with h|h;exact Or.inl h;exact Or.inr ((le_max_left _ _).trans h)
    have hCircleOut : x<B+2*K ∨ NLAPhaseWeightedCircleProgram.wholeEnd k K A (B+2*K) ≤ x := by
      rcases hx with h|h;exact Or.inl (by omega);exact Or.inr ((le_max_right _ _).trans h)
    exact (hmW x hCircleOut).trans ((congrFun (prepared_memory k 5 weightAssignments u4) x).trans
      ((hGMem x hCopyOut).trans ((hCopy.memory x hCopyOut).trans (congrFun hm0 x))))
  · intro i hi
    change f.indices i=s.indices i
    rw [hiW i (by omega)]
    exact (prepared_high k 5 i weightAssignments u4 hi (Or.inr rfl)).trans
      ((hGIdx i (by omega)).trans (by
        simp only [u3,scaleReady,Function.update_of_ne (by omega : i≠15)]
        exact (hCopy.indices i (by omega)).trans (prepared_high k 1 i copyAssignments s hi (Or.inl rfl))))
  · intro v hv
    exact (hrW v (by omega)).trans (hRe5 v (by omega))

end NLAPhaseRadialCircleExecution
