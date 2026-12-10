module

public import SpectralRegularisation.Implementation.BrentKungModularPowerCandidateWork
public import SpectralRegularisation.Implementation.BrentKungModularPowerCommitWork
public import SpectralRegularisation.Implementation.BrentKungModularPowerSquareWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerRound
open DeterministicSpectralRegularisation NLAPolynomialDegree
 NLABrentKungModularPowerProgram NLABrentKungModularPowerData NLABrentKungModularPowerAlgebra
 NLABrentKungModularPowerCandidate NLABrentKungModularPowerCommit NLABrentKungModularPowerSquare

theorem invariant_rebase (radix e exponent pbase mbase B n : ℕ)
 (M acc basePoly : Polynomial ℂ) (original middle final : MachineState)
 (hInv : Invariant radix e exponent pbase mbase B n M acc basePoly middle final)
 (hMemory : ∀ x,(x<B ∨ workspaceEnd radix e B≤x) → middle.memory x=original.memory x)
 (hIndices : ∀ r,22052≤r → middle.indices r=original.indices r)
 (hReals : ∀ r,32≤r → middle.registers r=original.registers r) :
 Invariant radix e exponent pbase mbase B n M acc basePoly original final := by
 exact ⟨hInv.toCache,hInv.zero,hInv.accumulatorDegree,hInv.baseDegree,hInv.accumulatorWords,
   hInv.baseWords,hInv.modulusWords,
   fun x hx => (hInv.memoryFrame x hx).trans (hMemory x hx),
   fun r hr => (hInv.indexFrame r hr).trans (hIndices r hr),
   fun r hr => (hInv.realFrame r hr).trans (hReals r hr)⟩

/-- A full positive-exponent iteration of this same fixed controller. All
branches, quotient steps, both products and coefficient copies are executed. -/
theorem round_trace (radix e exponent pbase mbase B n : ℕ)
 (hk : 2≤radix) (he : 0<e) (hn : 0<n) (hModulus : mbase+2*(e+1)≤B)
 (M acc basePoly : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
 (original s : MachineState) (hpc : s.pc=address radix 6)
 (hInv : Invariant radix e exponent pbase mbase B n M acc basePoly original s) :
 ∃ ticks final,execute (powerProgram radix) ticks s=some final ∧
   final.pc=address radix 6 ∧
   Invariant radix e exponent pbase mbase B (n/2)
     M (binaryAccumulator M acc basePoly (n%2)) ((basePoly*basePoly)%M) original final ∧
   ticks≤2*NLABrentKungModularProductProgram.productClock radix e+24*e+3*(n/2)+58 := by
 obtain ⟨t1,candidate,hCandidateTrace,hCandidatePc,hCandidateCache,hHalf,hBit,
   hCandidateWords,hAcc,hBase,hModulusWords,hCandidateMemory,hCandidateIndices,
   hCandidateReals,hCandidateClock⟩ :=
   candidate_trace radix e exponent pbase mbase B n hk he hn hModulus M acc basePoly hM hDegree
     original s hpc hInv
 obtain ⟨t2,committed,hCommitTrace,hCommitPc,hCommitCache,hNewAcc,hBase',hModulusWords',
   hCommitMemory,hCommitIndices,hCommitReals,hCommitClock⟩ :=
   commit_trace radix e exponent pbase mbase B n hModulus M acc basePoly candidate
     hCandidatePc hCandidateCache hBit hAcc hBase hModulusWords hCandidateWords
 have hNewAccDegree : (binaryAccumulator M acc basePoly (n%2)).degree < (e : WithBot ℕ) :=
   binaryAccumulator_degree e M acc basePoly (n%2) hM hDegree hInv.accumulatorDegree
 obtain ⟨t3,final,hSquareTrace,hSquarePc,hSquareInv,hSquareClock⟩ :=
   square_trace radix e exponent pbase mbase B n hk he hModulus M
     (binaryAccumulator M acc basePoly (n%2)) basePoly hM hDegree hNewAccDegree hInv.baseDegree
     committed hCommitPc hCommitCache ((hCommitIndices 22019 (by decide)).trans hHalf)
     hNewAcc hBase' hModulusWords'
 have hTrace : execute (powerProgram radix) (t1+t2+t3) s=some final := by
   rw [execute_add,execute_add,hCandidateTrace,Option.bind_some,hCommitTrace,
     Option.bind_some,hSquareTrace]
 refine ⟨t1+t2+t3,final,hTrace,hSquarePc,?_,by omega⟩
 apply invariant_rebase _ _ _ _ _ _ _ _ _ _ original committed final hSquareInv
 · intro x hx
   have hEnd := work_le_end radix e B
   have hOutsideAcc : x<B ∨ B+2*e≤x := by dsimp [workBase] at hEnd;omega
   obtain ⟨hOutsideTemp,hOutsideWork⟩ := outside_arena radix e B x hx
   exact (hCommitMemory x hOutsideAcc).trans
     ((hCandidateMemory x hOutsideTemp hOutsideWork).trans (hInv.memoryFrame x hx))
 · intro r hr
   exact (hCommitIndices r (by omega)).trans ((hCandidateIndices r hr).trans (hInv.indexFrame r hr))
 · intro r hr
   exact (hCommitReals r hr).trans ((hCandidateReals r hr).trans (hInv.realFrame r hr))

end NLABrentKungModularPowerRound
