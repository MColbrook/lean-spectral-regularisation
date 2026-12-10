module

public import SpectralRegularisation.Implementation.BrentKungLaurentPreparationSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentPreparationCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
  NLABrentKungLaurentPreparationProgram NLABrentKungLaurentPreparationSetup

theorem reverse_trace (radix e source B : ℕ) (hBefore : source+2*(e+1)≤B)
    (M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (s : MachineState) (hpc : s.pc=address radix 1)
    (hCount : s.indices 0=e+1) (hSource : s.indices 15=source) (hOutput : s.indices 16=B)
    (hWords : ∀ i<e+1,readComplex s.memory source i=M.coeff i) :
    ∃ final,execute (preparationProgram radix) (11*(e+1)+8) s=some final ∧
      final.pc=address radix 2 ∧
      (∀ i<e+1,readComplex final.memory B i=M.reverse.coeff i) ∧
      (∀ x,(x<B ∨ B+2*(e+1)≤x) → final.memory x=s.memory x) ∧
      (∀ r,7≤r → final.indices r=s.indices r) ∧
      (∀ r,2≤r → final.registers r=s.registers r) := by
  have hDisjoint : Disjoint (Set.Ico source (source+2*(e+1))) (Set.Ico B (B+2*(e+1))) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    simp only [Set.mem_Ico] at hx hy
    omega
  obtain ⟨result,hRun,hHalt,hPc,hOut⟩ :=
    NLAPolynomialReverseMachine.reverseProgram_correct (e+1) source B M {s with pc := 0}
      hDisjoint rfl hCount hSource hOutput hWords
  refine ⟨callResult radix 1 2 result,?_,rfl,?_,hOut.memory,hOut.indices,hOut.registers⟩
  · simpa only [Nat.add_assoc] using execute_call radix 1 2 NLAPolynomialReverseMachine.reverseProgram
      (by decide) rfl s result hpc (11*(e+1)+7) hRun hHalt
  · intro i hi
    have h := hOut.coefficients i hi
    rw [reverse_prefix e M hM hDegree] at h
    exact h

theorem reciprocal_trace (radix e B : ℕ) (hk : 2≤radix)
    (M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (s : MachineState) (hpc : s.pc=address radix 3)
    (hCount : s.indices 1041=e+1) (hPrecision : s.indices 1042=e+1)
    (hSource : s.indices 1040=B) (hWork : s.indices 1026=reciprocalBase e B)
    (hWords : ∀ i<e+1,readComplex s.memory B i=M.reverse.coeff i) :
    ∃ ticks final,execute (preparationProgram radix) ticks s=some final ∧
      final.pc=address radix 4 ∧ final.indices 1024=capacity e ∧
      e+1≤capacity e ∧ 0<capacity e ∧ capacity e<2*(e+1) ∧
      (∀ i<capacity e,readComplex final.memory (inverseBase e B) i=
        (NLANewtonReciprocal.inverseApprox M.reverse (Nat.clog 2 (e+1))).coeff i) ∧
      (∀ i<e+1,readComplex final.memory (inverseBase e B) i=
        (NLANewtonDivisionAlgebra.inverseAt M.reverse (e+1)).coeff i) ∧
      (∀ x,(x<reciprocalBase e B ∨ workspaceEnd radix e B≤x) → final.memory x=s.memory x) ∧
      (∀ r,1037≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) ∧
      ticks≤Nat.clog 2 (e+1)*(2*NLAToomRootExecution.rootClock radix (capacity e)+48*capacity e+102)+
        38*capacity e+3*Nat.clog 2 (e+1)+126 := by
  have hZero : M.reverse.coeff 0≠0 := by rw [NLANewtonReciprocal.monic_reverse_constant M hM];exact one_ne_zero
  obtain ⟨t,result,hRun,hHalt,hPc,hK,hP,hP2,hWB,hMP,hNP,hPositive,hUpper,
      hFWords,hGWords,hInverse,hMemory,hIndices,hRegisters,hClock⟩ :=
    NLATruncatedReciprocalMachine.reciprocalProgram_correct (NLAToomRootProgram.rootProgram radix)
      (NLAToomRootExecution.scratchWords radix) (NLAToomRootExecution.rootClock radix)
      (NLAToomProductBackend.productBackend radix hk) (e+1) (e+1) B (reciprocalBase e B)
      (Or.inl (by unfold reciprocalBase;omega)) M.reverse (reverse_support e M hM hDegree) hZero
      {s with pc := 0} rfl hCount hPrecision hSource hWork hWords
  have hEnd : reciprocalBase e B+10*capacity e+NLAToomRootExecution.scratchWords radix (capacity e)=
      workspaceEnd radix e B := by unfold workspaceEnd NLAToomRootExecution.scratchWords;ring
  simp only [Nat.max_self] at hGWords hClock
  have hUpper' : capacity e<2*(e+1) := by
    simpa only [capacity,Nat.max_self,Nat.max_eq_right (show 1≤e+1 by omega)] using hUpper
  have hClock' : t≤Nat.clog 2 (e+1)*
      (2*NLAToomRootExecution.rootClock radix (capacity e)+48*capacity e+102)+
      38*capacity e+3*Nat.clog 2 (e+1)+125 := by
    simpa only [capacity,Nat.max_self] using hClock
  refine ⟨t+1,callResult radix 3 4 result,
    execute_call radix 3 4 (reciprocalCode radix) (by decide) rfl s result hpc t hRun hHalt,
    rfl,hP,hMP,hPositive,hUpper',hGWords,hInverse,?_,hIndices,hRegisters,by omega⟩
  intro x hx
  apply hMemory x
  change x<reciprocalBase e B ∨
    reciprocalBase e B+10*capacity e+NLAToomRootExecution.scratchWords radix (capacity e)≤x
  rw [hEnd]
  exact hx

end NLABrentKungLaurentPreparationCalls
