module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorArgumentsWork; original source SHA256
2dd04c8e3aec6fc5c9e053ab7307a138549aa1593ddfda651c02d55ba02790b6. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientReferenceCauchyQueryLayout NLAFFTClientResolventQueryProductFrames NLAFFTClientResolventQueryCofactorGeometry
open NLAFFTClientResolventQueryCofactorProgram NLAFFTClientResolventQueryCofactorCalls
open NLAFFTClientResolventQueryCofactorData NLAFFTClientResolventQueryCofactorMetadata

theorem cofactor_arguments (onLeft : Bool) (radix n k p count queries lambda K L R B : ℕ)
    (s : MachineState) (h : Cache n k p count queries lambda K L R B s)
    (hT : s.indices 15=productEnd n k B) (hE : s.indices 17=smallEnd radix n k count B)
    (hV : s.indices 16=evaluationBase n k count (productEnd n k B)) :
    let t:=prepared onLeft radix 2 3 cofactorAssignments s
    t.indices 56000=k ∧ t.indices 56001=count ∧ t.indices 56002=productEnd n k B ∧
      t.indices 56003=smallEnd radix n k count B ∧ t.indices 56510=productEnd n k B ∧
      t.indices 56511=smallEnd radix n k count B ∧
      t.indices 56512=evaluationBase n k count (productEnd n k B) := by
  simp [prepared_index,cofactorAssignments,run,applyAssignment,value,destination,
    h.k_eq,h.count_eq,h.zero_eq,hT,hE,hV]

theorem transpose_arguments (onLeft : Bool) (radix n k p count queries lambda K L R B : ℕ)
    (s : MachineState) (h : Cache n k p count queries lambda K L R B s)
    (hRows : s.indices 56511=smallEnd radix n k count B)
    (hEnd : s.indices 17=cofactorEnd radix n k count B) :
    let t:=prepared onLeft radix 4 (if onLeft then 5 else 6) (transposeAssignments onLeft) s
    t.indices 56513=cofactorEnd radix n k count B ∧
      t.indices 56514=vectorBase onLeft radix n k count B ∧
      (onLeft=true → NLAOrdinaryRectangularTransposeData.Inputs count k
        (smallEnd radix n k count B) (cofactorEnd radix n k count B) t) := by
  cases onLeft
  · simp [prepared_index,transposeAssignments,run,applyAssignment,value,destination,
      h.zero_eq,hRows,hEnd,vectorBase]
  · refine ⟨?_,?_,?_⟩
    · simp [prepared_index,transposeAssignments,run,applyAssignment,value,destination,h.zero_eq,hEnd]
    · simp [prepared_index,transposeAssignments,run,applyAssignment,value,destination,h.zero_eq,hEnd,vectorBase]
    · intro _
      constructor <;> simp [prepared_index,transposeAssignments,run,applyAssignment,value,destination,
        h.count_eq,h.k_eq,h.zero_eq,hRows,hEnd]

theorem return_arguments (onLeft : Bool) (radix n k p count queries lambda K L R B : ℕ)
    (s : MachineState) (h : Cache n k p count queries lambda K L R B s)
    (hBase : s.indices 56514=vectorBase onLeft radix n k count B)
    (hVectorEnd : (if onLeft then s.indices 17 else s.indices 16)=vectorEnd onLeft radix n k count B)
    (hFullEnd : s.indices 17=finalEnd onLeft radix n k count B) :
    let t:=prepared onLeft radix 6 7 (returnAssignments onLeft) s
    t.indices 0=(if onLeft then k else count) ∧ t.indices 1=(if onLeft then count else k) ∧
      t.indices 15=vectorBase onLeft radix n k count B ∧ t.indices 16=vectorEnd onLeft radix n k count B ∧
      t.indices 17=finalEnd onLeft radix n k count B ∧ t.indices 18=finalEnd onLeft radix n k count B ∧
      t.indices 19=B := by
  cases onLeft <;> simp_all [prepared_index,returnAssignments,run,applyAssignment,value,destination,h.k_eq,h.count_eq,h.B_eq,h.zero_eq]

end NLAFFTClientResolventQueryCofactorArguments
