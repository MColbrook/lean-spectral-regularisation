module

public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeTransportWork

@[expose] public section

noncomputable section
namespace NLABrentKungInverseRepresentativeReductionCall
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungInverseRepresentativeProgram NLABrentKungInverseRepresentativeSetup
  NLABrentKungInverseRepresentativeAlgebra

/-- Actual ordinary remainder/pad call, with the reusable node arena wholly
before the subsequently computed GCD arena. -/
theorem reduction_trace (backend : NLAExternalUniformMatrixBackend.UniformBackend)
    (power NV e b m B : ℕ) (hk : 2 ≤ 2^power)
    (v M : Polynomial ℂ) (hv : v.degree < (NV : WithBot ℕ))
    (hM : M.Monic) (hDegree : M.natDegree=e)
    (hb : b+2*NV ≤ B) (hm : m+2*(e+1) ≤ B)
    (s : MachineState) (hpc : s.pc=address backend power 1)
    (hN : s.indices 2300=NV) (hCount : s.indices 2301=e+1)
    (hVBase : s.indices 2302=b) (hMBase : s.indices 2303=m)
    (hArena : s.indices 2304=reductionArena e B)
    (hCapacity : s.indices 2305=e) (hOutput : s.indices 2306=B)
    (hVWords : ∀ i < NV,readComplex s.memory b i=v.coeff i)
    (hMWords : ∀ i < e+1,readComplex s.memory m i=M.coeff i) :
    ∃ ticks final,execute (inverseRepresentativeProgram backend power) ticks s=some final ∧
      final.pc=address backend power 2 ∧
      (∀ i < e,readComplex final.memory B i=(v%M).coeff i) ∧
      (∀ x,x < B ∨ gcdArena power NV e B ≤ x → final.memory x=s.memory x) ∧
      (∀ i,2360 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → final.registers i=s.registers i) ∧
      ticks ≤ NLAPolynomialRemainderNodeCalls.divisionClock (2^power) NV (e+1) e+19*e+50 := by
  have hBefore : B ≤ reductionArena e B := by dsimp [reductionArena];omega
  have hBound : M.degree ≤ (e : WithBot ℕ) := by
    rw [degree_eq_natDegree hM.ne_zero,hDegree]
  obtain ⟨ticks,result,hr,hh,hPc,hClock,hCountOut,hDest,hWords,hMem,hIndices,hReals⟩:=
    NLAPolynomialRemainderNode.nodeProgram_correct (2^power) NV (e+1) b m
      (reductionArena e B) e B hk (hb.trans hBefore) (hm.trans hBefore)
      (by rfl) v M hM hv (modulus_support e M hM hDegree) hBound {s with pc:=0} rfl
      hN hCount hVBase hMBase hArena hCapacity hOutput hVWords hMWords
  rw [hDegree] at hClock hMem
  refine ⟨ticks+1,callResult backend power 1 2 result,
    execute_call backend power 1 2 (NLAPolynomialRemainderNodeProgram.nodeProgram (2^power))
      (by decide) rfl s result hpc ticks hr hh,rfl,?_,?_,hIndices,hReals,by omega⟩
  · change ∀ i < e,readComplex result.memory B i=(v%M).coeff i
    simpa only [modByMonic_eq_mod _ hM] using hWords
  · intro x hx
    change result.memory x=s.memory x
    rcases hx with hx|hx
    · exact hMem x (Or.inl hx) (Or.inl (hx.trans_le hBefore))
    · have hOrder := (ordered_buffers power NV e B).2
      apply hMem x
      · right
        dsimp [reductionArena] at hOrder
        omega
      · exact Or.inr ((node_workspace_before power NV e B).trans hx)

end NLABrentKungInverseRepresentativeReductionCall
end
