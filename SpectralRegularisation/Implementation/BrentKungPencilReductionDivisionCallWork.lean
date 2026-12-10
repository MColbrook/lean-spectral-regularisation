module

public import SpectralRegularisation.Implementation.BrentKungPencilReductionGcdCallWork

@[expose] public section

noncomputable section
set_option maxRecDepth 32768
namespace NLABrentKungPencilReductionDivisionCall
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungPencilReductionProgram

def divisionClock (power N Uq d : ℕ) : ℕ :=
  let P:=NLAPolynomialRemainderNodeCalls.workCapacity N d
  let K:=Nat.clog 2 (max (d+1) (N-d))
  K*(2*NLAToomRootExecution.rootClock (2^power) P+48*P+102)+
    2*NLAToomRootExecution.rootClock (2^power) P+113*P+52*N+11*(N-d)+
    23*(d+1)+49*Uq+3*K+446

/-- The concrete division program returns the actual quotient at its computed
P/wb addresses. The divisor's monicity is mathematical data derived by GCD. -/
theorem division_trace (power b next N Uq psrc qsrc arena : ℕ)
    (hLocation : b=3 ∧ next=4 ∨ b=5 ∧ next=6) (hk : 2 ≤ 2^power)
    (p q : Polynomial ℂ) (hq : q.Monic) (hp : p.degree < (N : WithBot ℕ))
    (hQSupport : q.degree < (Uq : WithBot ℕ)) (hQBeforeDegree : q.natDegree < N)
    (hPBefore : psrc+2*N ≤ arena) (hQBefore : qsrc+2*Uq ≤ arena)
    (s : MachineState) (hpc : s.pc=address power b)
    (hN : s.indices 1041=N) (hUq : s.indices 1045=Uq)
    (hPBase : s.indices 1040=psrc) (hQBase : s.indices 1044=qsrc) (hArena : s.indices 1047=arena)
    (hPWords : ∀ i < N,readComplex s.memory psrc i=p.coeff i)
    (hQWords : ∀ i < Uq,readComplex s.memory qsrc i=q.coeff i) :
    let P:=NLAPolynomialRemainderNodeCalls.workCapacity N q.natDegree
    let wb:=arena+2*Uq+2*(q.natDegree+1)+2*N
    ∃ ticks final,execute (reductionProgram power) ticks s=some final ∧
      final.pc=address power next ∧ final.indices 1024=P ∧ final.indices 1026=wb ∧
      0 < P ∧ P < 2*max 1 (max (q.natDegree+1) (N-q.natDegree)) ∧
      (p/q).degree < (P : WithBot ℕ) ∧
      (∀ i < P,readComplex final.memory (wb+2*P) i=(p/q).coeff i) ∧
      (∀ x,x < arena ∨ wb+10*P+NLAToomRootExecution.scratchWords (2^power) P ≤ x →
        final.memory x=s.memory x) ∧
      (∀ i,1065 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,34 ≤ i → final.registers i=s.registers i) ∧
      ticks ≤ divisionClock power N Uq q.natDegree+1 := by
  have hLeading : q.leadingCoeff=1 := hq
  have hNorm : NLAComplexPolynomialScale.scaledPolynomial q q.leadingCoeff=q := by
    ext i
    simp only [NLAComplexPolynomialScale.scaledPolynomial_coeff,hLeading,div_one]
  obtain ⟨ticks,result,he,hh,hFinalPc,hSaved,hP,hWork,hM,hMP,hLP,hPositive,hUpper,hQuot,hRem,hMem,hIndices,hReals,hClock⟩:=
    NLAToomPolynomialDivisionMachine.divisionProgram_correct (2^power) hk N Uq psrc qsrc arena
      hPBefore hQBefore p q hq.ne_zero hp hQSupport {s with pc:=0} rfl
      hN hUq hPBase hQBase hArena hPWords hQWords
  simp only [hNorm] at hP hWork hM hMP hLP hPositive hUpper hQuot hRem hMem hClock
  have hQuotSupport:=NLANewtonDivisionAlgebra.quotient_support N p q hq hQBeforeDegree hp
  rw [divByMonic_eq_div _ hq] at hQuotSupport
  refine ⟨ticks+1,callResult power b next result,
    execute_call power b next
      (NLAFastPolynomialDivisionMachine.divisionProgram (NLAToomRootProgram.rootProgram (2^power)))
      (by rcases hLocation with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
      (by rcases hLocation with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl) s result hpc ticks he hh,
    rfl,hP,hWork,hPositive,hUpper,?_,hQuot,hMem,hIndices,hReals,?_⟩
  · exact hQuotSupport.trans_le (by exact_mod_cast hLP)
  · dsimp only [divisionClock,NLAPolynomialRemainderNodeCalls.workCapacity]
    omega

end NLABrentKungPencilReductionDivisionCall
