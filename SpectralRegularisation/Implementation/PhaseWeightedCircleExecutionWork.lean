module

public import SpectralRegularisation.Implementation.PhaseWeightedCircleProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightedCircleExecution
open DeterministicSpectralRegularisation NLAPhaseWeightedCircleProgram NLAPhaseWeightLayout

theorem weightedCircleProgram_correct (k K source B : ℕ) (hk : 2 ≤ k)
    (g : Polynomial ℂ) (c0 : ℂ) (hg : g.natDegree<K) (hSource : source+2*K ≤ B)
    (s : MachineState) (hp : s.pc=0) (hK : s.indices 40000=K)
    (hS : s.indices 40001=source) (hB : s.indices 40002=B)
    (hInput : NLAExponentialWeightCoefficientProgram.coefficientInput s=c0)
    (hG : ∀ i : ℕ,i<K  →  NLAPolynomialDegree.readComplex s.memory source i=g.coeff i) :
    ∃ A exponent ticks f j,A=2^exponent ∧
      execute (weightedCircleProgram k) ticks s=some f ∧ Halted (weightedCircleProgram k) f ∧
      f.pc=(beforePhase k).length+(NLAPhaseMultipointProgram.address k 8+6) ∧
      ticks ≤ wholeClock k K A ∧ j<NLAPhaseMultipointProgram.sampleCount (outputCount K A) ∧
      f.indices 1=j ∧ f.indices 40101=workspaceEnd k K A B ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=
        NLACayleyGridMachine.flatSample (NLAPhaseMultipointProgram.mesh (outputCount K A)) 1 j ∧
      ‖(⟨f.registers 4,f.registers 5⟩:ℂ)‖=1 ∧
      (49/50:ℝ)*sSup ((fun z : ℂ=>‖(g*NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)).eval z‖) ''
        Metric.sphere 0 1) ≤ ‖(g*NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)).eval
          (⟨f.registers 4,f.registers 5⟩:ℂ)‖ ∧
      1 ≤ A ∧ NLADyadicWeightBudget.coordinateBudget c0 ≤ (A:ℝ) ∧
      (A:ℝ) ≤ 2*NLADyadicWeightBudget.coordinateBudget c0 ∧
      (∀ x : ℕ,x<B ∨ wholeEnd k K A B ≤ x  →  f.memory x=s.memory x) ∧
      (∀ i : ℕ,40200 ≤ i  →  f.indices i=s.indices i) ∧
      (∀ r : ℕ,42 ≤ r  →  f.registers r=s.registers r) := by
  let tail:=setup k++(NLAPhaseMultipointProgram.phaseProgram k).map
    (relocateInstruction (weightLength k+2) .halt)
  obtain ⟨A,e,t0,u,hA,he0,hstop,hpu,ht0,h0,h15,h17,h19,hPos,hLow,hUp,hWords,hDegree,hm0,hi0,hr0⟩:=
    NLAPhaseWeightCaller.weightProgram_in_caller [] tail (weightStop k) k K source B hk g c0 hg hSource
      s (by simpa using hp) hK hS hB hInput hG
  change execute (embedProgram [] (NLAPhaseWeightProgram.weightProgram k) tail (weightStop k)) t0 s=some u at he0
  change (embedProgram [] (NLAPhaseWeightProgram.weightProgram k) tail (weightStop k))[u.pc]?=some (weightStop k) at hstop
  rw [←as_weight_embed] at he0 hstop
  let v:=phaseReady k u
  have heSetup : execute (weightedCircleProgram k) 3 u=some v := setup_execute k u hstop
  have hvN : v.indices 0=outputCount K A := by simpa [v,phaseReady] using h0
  have hvP : v.indices 15=productBase K A B := by simpa [v,phaseReady] using h15
  have hvB : v.indices 17=workspaceEnd k K A B := by simpa [v,phaseReady] using h17
  have hN : 0<outputCount K A := outputCount_positive K A (by omega)
  have hBefore : productBase K A B+2*outputCount K A ≤ workspaceEnd k K A B := by
    have h:= (arena_bounds k K A B).2.2.2
    unfold outputCount at *
    omega
  obtain ⟨t1,f,j,he1,hh,hpf,ht1,hj,hfj,hz,hnorm,hnear,hm1,hi1,hr1⟩:=
    NLAPhaseMultipointCaller.phaseProgram_in_caller (beforePhase k) [] .halt
      k (outputCount K A) (productBase K A B) (workspaceEnd k K A B) hk hN 1 (by norm_num)
      (g*NLAExponentialWeightApproximation.weightPolynomial c0 (64*A)) hDegree hBefore
      v (by simp [v,phaseReady,beforePhase_length]) hvN hvP hvB
      (by simp [v,phaseReady]) hWords
  change execute (weightedCircleProgram k) t1 v=some f at he1
  refine ⟨A,e,t0+3+t1,f,j,hA,?_,hh,hpf,?_,hj,hfj,?_,hz,hnorm,hnear,hPos,hLow,hUp,?_,?_,?_⟩
  · rw [execute_add,execute_add,he0,Option.bind_some,heSetup,Option.bind_some];exact he1
  · unfold wholeClock;omega
  · rw [hi1 40101 (by decide)]
    simpa [v,phaseReady] using h17
  · intro x hx
    have hWeight : x<B ∨ workspaceEnd k K A B ≤ x := by
      rcases hx with hx|hx
      · exact Or.inl hx
      · exact Or.inr ((le_max_left _ _).trans hx)
    have hPhase : x<workspaceEnd k K A B ∨
        NLAPhaseMultipointExecution.phaseEnd k (outputCount K A) (workspaceEnd k K A B) ≤ x := by
      rcases hx with hx|hx
      · left;unfold workspaceEnd scratchBase productBase taylorPad gPad;omega
      · exact Or.inr ((le_max_right _ _).trans hx)
    exact (hm1 x hPhase).trans (hm0 x hWeight)
  · intro i hi
    rw [hi1 i (by omega)]
    simpa [v,phaseReady,Function.update_of_ne (by omega : i≠40101),
      Function.update_of_ne (by omega : i≠40100)] using hi0 i (by omega)
  · intro r hr
    rw [hr1 r (by omega)]
    simpa [v,phaseReady,Function.update_of_ne (by omega : r≠40)] using hr0 r hr

end NLAPhaseWeightedCircleExecution
