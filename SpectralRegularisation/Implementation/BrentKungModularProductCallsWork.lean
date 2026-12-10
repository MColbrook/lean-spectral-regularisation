module

public import SpectralRegularisation.Implementation.BrentKungModularProductSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularProductCalls
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABrentKungModularProductProgram NLABrentKungModularProductSetup Polynomial

theorem multiplication_trace (k e a b B : ℕ) (hk : 2 ≤ k) (he : 0 < e)
    (hA : a+2*e ≤ B) (hB : b+2*e ≤ B) (p q : Polynomial ℂ)
    (hp : p.degree < (e : WithBot ℕ)) (hq : q.degree < (e : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=address k 1)
    (hE : s.indices 0=e) (hLeft : s.indices 15=a) (hRight : s.indices 16=b)
    (hProduct : s.indices 17=B) (hScratch : s.indices 18=B+4*e)
    (hP : ∀ i<e,readComplex s.memory a i=p.coeff i)
    (hQ : ∀ i<e,readComplex s.memory b i=q.coeff i) :
    ∃ ticks final, execute (modularProductProgram k) ticks s=some final ∧
      final.pc=address k 2 ∧
      (∀ i<productCount e,readComplex final.memory B i=(p*q).coeff i) ∧
      (∀ x,(x<B ∨ divisionBase k e B ≤ x) → final.memory x=s.memory x) ∧
      (∀ r,1024≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) ∧
      ticks ≤ NLAToomRootExecution.rootClock k e+1 := by
  obtain ⟨t,result,hRun,hHalt,hPc,hWords,hMemory,hIndices,hRegisters,hClock⟩ :=
    NLAToomRootExecution.root_execution k e a b B hk he p q hp hq (Or.inl hA) (Or.inl hB)
      {s with pc := 0} rfl hE hLeft hRight hProduct hScratch hP hQ
  refine ⟨t+1,callResult k 1 2 result,
    execute_call k 1 2 (NLAToomRootProgram.rootProgram k) (by decide) rfl s result hpc t hRun hHalt,
    rfl,hWords,hMemory,hIndices,hRegisters,by omega⟩

theorem remainder_trace (k e m output B : ℕ) (hk : 2 ≤ k) (he : 0 < e)
    (hModulus : m+2*(e+1) ≤ B) (hOutput : output+2*e ≤ B)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hp : p.degree < (productCount e : WithBot ℕ))
    (s : MachineState) (hpc : s.pc=address k 3)
    (hN : s.indices 2300=productCount e) (hMq : s.indices 2301=e+1)
    (hPBase : s.indices 2302=B) (hMBase : s.indices 2303=m)
    (hWork : s.indices 2304=divisionBase k e B) (hC : s.indices 2305=e)
    (hOut : s.indices 2306=output)
    (hP : ∀ i<productCount e,readComplex s.memory B i=p.coeff i)
    (hModulusWords : ∀ i<e+1,readComplex s.memory m i=M.coeff i) :
    ∃ ticks final, execute (modularProductProgram k) ticks s=some final ∧
      final.pc=address k 4 ∧
      (∀ i<e,readComplex final.memory output i=(p%M).coeff i) ∧
      (∀ x,(x<output ∨ output+2*e≤x) →
        (x<B ∨ workspaceEnd k e B≤x) → final.memory x=s.memory x) ∧
      (∀ r,2360≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) ∧
      ticks ≤ NLAPolynomialRemainderNodeCalls.divisionClock k (productCount e) (e+1) e+19*e+50 := by
  have hBound : M.degree ≤ (e : WithBot ℕ) := by
    rw [degree_eq_natDegree hM.ne_zero,hDegree]
  have hSupport : M.degree < ((e+1 : ℕ) : WithBot ℕ) :=
    hBound.trans_lt (by exact_mod_cast Nat.lt_succ_self e)
  have hPBefore : B+2*productCount e ≤ divisionBase k e B := by
    unfold productCount divisionBase
    omega
  have hQBefore : m+2*(e+1) ≤ divisionBase k e B :=
    hModulus.trans (divisionBase_ge k e B)
  have hOutputBefore : output+2*e ≤ divisionBase k e B :=
    hOutput.trans (divisionBase_ge k e B)
  obtain ⟨t,result,hRun,hHalt,hPc,hClock,hCount,hDestination,hWords,hMemory,hIndices,hRegisters⟩ :=
    NLAPolynomialRemainderNode.nodeProgram_correct k (productCount e) (e+1) B m
      (divisionBase k e B) e output hk hPBefore hQBefore hOutputBefore p M hM hp hSupport hBound
      {s with pc := 0} rfl hN hMq hPBase hMBase hWork hC hOut hP hModulusWords
  rw [hDegree] at hClock hMemory
  have hEnd := remainder_workspace_le k e B he
  refine ⟨t+1,callResult k 3 4 result,
    execute_call k 3 4 (NLAPolynomialRemainderNodeProgram.nodeProgram k) (by decide) rfl s result hpc t hRun hHalt,
    rfl,?_,?_,hIndices,hRegisters,by omega⟩
  · change ∀ i<e,readComplex result.memory output i=(p%M).coeff i
    simpa only [modByMonic_eq_mod _ hM] using hWords
  · intro x hOutFrame hWorkFrame
    apply hMemory x hOutFrame
    rcases hWorkFrame with hBefore|hAfter
    · exact Or.inl (hBefore.trans_le (divisionBase_ge k e B))
    · exact Or.inr (hEnd.trans hAfter)

end NLABrentKungModularProductCalls
