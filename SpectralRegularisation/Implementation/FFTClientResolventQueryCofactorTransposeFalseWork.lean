module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorTransposeFalseWork; original source SHA256
9b51a55ee91f436bb13406b87f7ad906939fc3cdc463b095f214da5dc518574b. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorTransposeDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorTransposeFalse
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientResolventQueryCofactorGeometry NLAFFTClientResolventQueryCofactorMeaning
open NLAFFTClientResolventQueryCofactorProgram NLAFFTClientResolventQueryCofactorCalls
open NLAFFTClientResolventQueryCofactorData NLAFFTClientResolventQueryCofactorMetadata
open NLAFFTClientResolventQueryCofactorArguments NLAFFTClientResolventQueryCofactorTransposeData

theorem transpose_false_execute (radix n k p count queries lambda K L R B : ℕ)
    (s : MachineState) (hp : s.pc=address false radix 4)
    (h : Cache n k p count queries lambda K L R B s)
    (hRows : s.indices 56511=smallEnd radix n k count B)
    (hEnd : s.indices 17=cofactorEnd radix n k count B)
    (hRowEnd : s.indices 16=NLASelectedCofactorBatchLayout.workBase count k (smallEnd radix n k count B)) :
    ∃ticks final,Output false radix n k p count queries lambda K L R B ticks s final := by
  let final:=prepared false radix 4 6 (transposeAssignments false) s
  have he : execute (cofactorProgram false radix) 3 s=some final :=
    setup_execution false radix 4 6 (transposeAssignments false) (by decide) rfl s hp
  have hArgs:=transpose_arguments false radix n k p count queries lambda K L R B s h hRows hEnd
  have hc : Cache n k p count queries lambda K L R B final :=
    cache_prepared false radix n k p count queries lambda K L R B 4 6
      (transposeAssignments false) s h (Or.inr (Or.inl rfl))
  have hm : final.memory=s.memory := prepared_memory false radix 4 6 (transposeAssignments false) s
  refine ⟨3,final,he,prepared_pc false radix 4 6 (transposeAssignments false) s,hc,hArgs.2.1,?_,?_,?_,?_,?_,?_,?_⟩
  · change (prepared false radix 4 6 (transposeAssignments false) s).indices 16=
      NLASelectedCofactorBatchLayout.workBase count k (smallEnd radix n k count B)
    simpa [prepared_index,transposeAssignments,run,applyAssignment,value,destination] using hRowEnd
  · change (prepared false radix 4 6 (transposeAssignments false) s).indices 17=cofactorEnd radix n k count B
    simpa [prepared_index,transposeAssignments,run,applyAssignment,value,destination] using hEnd
  · intro node hn i hi
    simp only [vectorBase,selectedIndex,Bool.false_eq_true,ite_false,hm]
  · intro x hx
    exact congrFun hm x
  · intro i hi
    exact setting_high false radix 4 6 (transposeAssignments false) s
      (Or.inr (Or.inr (Or.inl rfl))) i hi
  · intro i hi
    exact congrFun (prepared_reals false radix 4 6 (transposeAssignments false) s) i
  · simp

end NLAFFTClientResolventQueryCofactorTransposeFalse
