module

public import SpectralRegularisation.Implementation.BrentKungModularPowerRoundWork
public import SpectralRegularisation.Implementation.BrentKungModularPowerFinishWork
public import SpectralRegularisation.Implementation.BrentKungModularPowerClockWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree
 NLABrentKungModularPowerProgram NLABrentKungModularPowerData NLABrentKungModularPowerAlgebra
 NLABrentKungModularPowerSemantics NLABrentKungModularPowerRound
 NLABrentKungModularPowerFinish NLABrentKungModularPowerClock

/-- Strong induction eliminates all iteration traces from the input contract. -/
theorem loop_trace (radix e exponent pbase mbase B n : ℕ)
 (hk : 2≤radix) (he : 0<e) (hModulus : mbase+2*(e+1)≤B)
 (M acc basePoly : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
 (original s : MachineState) (hpc : s.pc=address radix 6)
 (hInv : Invariant radix e exponent pbase mbase B n M acc basePoly original s) :
 ∃ ticks final,execute (powerProgram radix) ticks s=some final ∧ Halted (powerProgram radix) final ∧
   final.pc=address radix 20 ∧ ticks≤loopClock radix e n ∧
   final.indices 0=e ∧ final.indices 16=B ∧ final.indices 17=workspaceEnd radix e B ∧
   (∀ i<e,readComplex final.memory B i=(binaryResult M acc basePoly n).coeff i) ∧
   (∀ x,(x<B ∨ workspaceEnd radix e B≤x) → final.memory x=original.memory x) ∧
   (∀ r,22052≤r → final.indices r=original.indices r) ∧
   (∀ r,32≤r → final.registers r=original.registers r) := by
 induction n using Nat.strong_induction_on generalizing acc basePoly s with
 | h n ih =>
   by_cases hZero : n=0
   · subst n
     obtain ⟨final,hRun,hHalt,hPc,hCount,hPointer,hEnd,hMemory,hReals,hIndices⟩ :=
       finish_trace radix e exponent pbase mbase B s hpc hInv.toCache hInv.zero
     refine ⟨6,final,hRun,hHalt,hPc,by rw [loopClock_zero],hCount,hPointer,hEnd,?_,?_,?_,?_⟩
     · intro i hi
       rw [hMemory]
       have hResult : binaryResult M acc basePoly 0=acc := by rw [binaryResult];simp
       rw [hResult]
       exact hInv.accumulatorWords i hi
     · intro x hx
       rw [hMemory]
       exact hInv.memoryFrame x hx
     · intro r hr
       exact (hIndices r hr).trans (hInv.indexFrame r hr)
     · intro r hr
       rw [hReals]
       exact hInv.realFrame r hr
   · have hn : 0<n := Nat.pos_of_ne_zero hZero
     obtain ⟨tr,middle,hRound,hMiddlePc,hMiddleInv,hRoundClock⟩ :=
       round_trace radix e exponent pbase mbase B n hk he hn hModulus
         M acc basePoly hM hDegree original s hpc hInv
     obtain ⟨tt,final,hTail,hHalt,hPc,hTailClock,hCount,hPointer,hEnd,hWords,hMemory,hIndices,hReals⟩ :=
       ih (n/2) (Nat.div_lt_self hn (by decide))
         (binaryAccumulator M acc basePoly (n%2)) ((basePoly*basePoly)%M) middle hMiddlePc hMiddleInv
     refine ⟨tr+tt,final,?_,hHalt,hPc,?_,hCount,hPointer,hEnd,?_,hMemory,hIndices,hReals⟩
     · rw [execute_add,hRound,Option.bind_some,hTail]
     · rw [loopClock_step radix e n hn]
       omega
     · have hResult : binaryResult M acc basePoly n=
           binaryResult M (binaryAccumulator M acc basePoly (n%2)) ((basePoly*basePoly)%M) (n/2) := by
         rw [binaryResult,dite_eq_right hZero]
       rw [hResult]
       exact hWords

end NLABrentKungModularPowerLoop
